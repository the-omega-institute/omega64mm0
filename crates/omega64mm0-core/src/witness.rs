//! Bind the auxiliary conversions to the program and the actual proof nodes.
use crate::conversion::{word, App, Step};
use crate::reader::Cursor;
use crate::text::{Aux, Expected};
use crate::unify::MATCH;
use crate::{binds, Goal, Node};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type Check<T> = Result<T, &'static str>;

#[derive(Clone, Copy)]
struct Accum {
    at: usize,
    value: u64,
}

#[derive(Clone, Copy)]
struct Factor {
    x: u64,
    mask: u64,
    signed: bool,
    negative: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn arithmetic(op:u64)->bool {
    9<=op<=14 || op==23 || op==30 || op==31 || op==33
}

spec fn linked(n:Node,k:usize)->bool {
    (arithmetic(n.op) || n.op==7 || n.op==8 || n.op==15
        || ((n.op==28 || n.op==29) && n.refs&2!=0)) && (n.refs>>k)&1==1
}

spec fn links(a:Seq<Aux>,i:usize,n:Node,k:int,p:int,end:int)->bool
    decreases 3-k,
{
    if k>=3 {p==end}
    else if linked(n,k as usize) {
        0<=p<a.len() && a[p]==Aux::Link(i,k as usize) && links(a,i,n,k+1,p+1,end)
    } else {links(a,i,n,k+1,p,end)}
}

spec fn step_at(a:Seq<Aux>,i:usize,first:int,k:int)->bool {
    &&& 0<=first<=k<a.len()
    &&& match a[k] {Aux::Calc(row,j,_,_,_)=>row==i && j==k-first, _=>false}
}

spec fn batch(a:Seq<Aux>,i:usize,n:Node,p:int,first:int,end:int)->bool {
    &&& 0<=p<=first<=end<=a.len()
    &&& links(a,i,n,0,p,first)
    &&& (end>first)==arithmetic(n.op)
    &&& forall |k:int| first<=k<end ==> #[trigger] step_at(a,i,first,k)
}

spec fn unsigned(x:u64,y:u64)->Factor {
    Factor {x,mask:y,signed:false,negative:false}
}

// The top bit of a signed multiplier has weight -2^15.
spec fn product(a:Seq<Aux>,f:Factor,k:u32,acc:u64,p:int,last:Accum)->bool
    decreases 64-k,
{
    if k>=64 {p==last.at && acc==last.value}
    else if (f.mask>>k)&1==1 || (f.mask==0 && k==0) {
        let term=if f.mask==0 {0u64} else {f.x<<k};
        let sub=f.negative != (f.signed && k==15);
        let sum=if sub {acc+0x10000000000000000-term} else {acc+term};
        &&& 0<=p<last.at<=a.len()
        &&& operation(a,p,acc,term,sub)
        &&& product(a,f,(k+1) as u32,(sum%0x10000000000000000) as u64,p+1,last)
    } else {product(a,f,(k+1) as u32,acc,p,last)}
}

spec fn group_ok(t:Expected,i:usize,p:int,f:int,end:int)->bool {
    let g=t.goals@[i as int];
    &&& batch(t.aux@,i,t.graph@[i as int],p,f,end)
    &&& g.op==13 ==> weighted(t.aux@,g,f,end)
    &&& g.op==14 ==> g.y>0 && ticks(t.aux@,g.x,g.y,0,f,end)
    &&& g.op==23 ==> (exists |last:Accum| last.at==end &&
        #[trigger] product(t.aux@,unsigned(g.x,g.y),0,0,f,last))
    &&& (g.op==11 || g.op==12 || g.op==30 || g.op==31) ==> divided(t.aux@,g.op,g.x,g.y,f,end)
    &&& (g.op==9 || g.op==10 || g.op==33) ==> (g.z<4 && (g.op==9 ==> g.z==0)
        && lanes(t.aux@,g,0,Accum {at:f as usize,value:0},end))
}

spec fn row(t:Expected,i:usize,p:int,end:int)->bool {
    let g=t.goals@;
    let n=t.graph@[i as int];
    &&& i<t.graph@.len()==g.len()
    &&& n.op==g[i as int].op && 1<=n.op<=33 && n.refs<8
    &&& crate::derivation::inputs(g,i as int,n)
    &&& crate::derivation::arity(g[i as int],n.refs)
    &&& exists |f:int| #[trigger] group_ok(t,i,p,f,end)
}

spec fn ordered(t:Expected,i:int,p:int)->bool
    decreases t.graph@.len()-i,
{
    if i>=t.graph@.len() {p==t.aux@.len()} else {
        exists |end:int| #[trigger] row(t,i as usize,p,end) && ordered(t,i+1,end)
    }
}

pub(crate) closed spec fn schedule(t:Expected)->bool {
    t.graph@.len()==t.goals@.len() && ordered(t,0,0)
}

proof fn advance(t:Expected,i:usize,p:usize,end:usize)
    requires i<t.graph@.len(),row(t,i,p as int,end as int),
    ensures ordered(t,i+1,end as int) ==> ordered(t,i as int,p as int),
{
    reveal_with_fuel(ordered,2);
    if ordered(t,i+1,end as int) {
        assert((i as int)<t.graph@.len());
        assert(row(t,(i as int) as usize,p as int,end as int));
        assert(exists |e:int| #[trigger] row(t,i,p as int,e) && ordered(t,i+1,e));
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires p<=a.len(),calc==arithmetic(n.op),
    ensures r.is_ok() ==> p<=r.unwrap()<=a.len() && links(a@,i,n,0,p as int,r.unwrap() as int),
))]
fn references(a: &[Aux], i: usize, n: Node, p: usize, calc: bool) -> Check<usize> {
    let enabled =
        calc || matches!(n.op, 7 | 8 | 15) || (matches!(n.op, 28 | 29) && n.refs & 2 != 0);
    let mut k = 0;
    let mut at = p;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k<=3, p<=at<=a.len(),calc==arithmetic(n.op),
            enabled==(arithmetic(n.op) || n.op==7 || n.op==8 || n.op==15
                || ((n.op==28 || n.op==29) && n.refs&2!=0)),
            forall |end:int| #[trigger] links(a@,i,n,k as int,at as int,end)
                ==> links(a@,i,n,0,p as int,end),
        decreases 3-k,
    ))]
    while k < 3 {
        #[cfg(verus_keep_ghost)]
        let before = at;
        if enabled && (n.refs >> k) & 1 == 1 {
            if at >= a.len() {
                return Err(MATCH);
            }
            match a[at] {
                Aux::Link(r, s) => {
                    if r != i || s != k {
                        return Err(MATCH);
                    }
                }
                _ => return Err(MATCH),
            }
            at += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |end:int| #[trigger] links(a@,i,n,k+1,at as int,end)
                implies links(a@,i,n,0,p as int,end) by {
                reveal_with_fuel(links,2);
                assert(links(a@,i,n,k as int,before as int,end));
            }
        }
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(links(a@,i,n,3,at as int,at as int));}
    Ok(at)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires start.at<=end<=a.len(),
    ensures r.is_ok() ==> start.at<=r.unwrap().at<=end &&
        product(a@,f,0,start.value,start.at as int,r.unwrap()),
))]
fn multiplication(a: &[Aux], f: Factor, start: Accum, end: usize) -> Check<Accum> {
    let mut p = start.at;
    let mut acc = start.value;
    let mut k = 0u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k<=64, start.at<=p<=end<=a.len(),
            forall |last:Accum| p<=last.at<=end && #[trigger] product(a@,f,k,acc,p as int,last)
                ==> product(a@,f,0,start.value,start.at as int,last),
        decreases 64-k,
    ))]
    while k < 64 {
        if (f.mask >> k) & 1 == 1 || (f.mask == 0 && k == 0) {
            let term = if f.mask == 0 { 0 } else { f.x << k };
            let sub = f.negative != (f.signed && k == 15);
            if p >= end {
                return Err(MATCH);
            }
            operation_at(a, p, acc, term, sub)?;
            let next = word(acc, term, sub).value;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(next==(if sub {acc+0x10000000000000000-term} else {acc+term})%0x10000000000000000);
                assert forall |last:Accum| p<last.at<=end && #[trigger] product(a@,f,(k+1) as u32,next,p+1,last)
                    implies product(a@,f,0,start.value,start.at as int,last) by {
                    reveal_with_fuel(product,2);
                    assert(product(a@,f,k,acc,p as int,last));
                }
            }
            acc = next;
            p += 1;
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall |last:Accum| p<=last.at<=end && #[trigger] product(a@,f,(k+1) as u32,acc,p as int,last)
                    implies product(a@,f,0,start.value,start.at as int,last) by {
                    reveal_with_fuel(product,2);
                    assert(product(a@,f,k,acc,p as int,last));
                }
            }
        }
        k += 1;
    }
    let last = Accum { at: p, value: acc };
    #[cfg(verus_keep_ghost)]
    proof! {assert(product(a@,f,64,acc,p as int,last));}
    Ok(last)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires p<=t.aux.len(),i<t.graph.len(),t.graph.len()==t.goals.len(),
    ensures r.is_ok() ==> p<=r.unwrap()<=t.aux.len() && row(t,i,p as int,r.unwrap() as int),
))]
fn group(t: Expected, i: usize, p: usize) -> Check<usize> {
    let n = t.graph[i];
    if !binds(t.goals, i, &n) || !crate::derivation::canonical(&t.goals[i], n.refs) {
        return Err(MATCH);
    }
    let calc = matches!(n.op, 9..=14 | 23 | 30 | 31 | 33);
    let a = t.aux;
    let first = references(a, i, n, p, calc)?;
    let mut at = first;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant first<=at<=a.len(),
            forall |k:int| first<=k<at ==> #[trigger] step_at(a@,i,first as int,k),
        decreases a.len()-at,
    ))]
    while at < a.len() {
        match a[at] {
            Aux::Calc(r, j, _, _, _) => {
                if r != i {
                    break;
                }
                if j != at - first {
                    return Err(MATCH);
                }
            }
            _ => break,
        }
        #[cfg(verus_keep_ghost)]
        proof! {assert(step_at(a@,i,first as int,at as int));}
        at += 1;
    }
    if (at > first) != calc {
        return Err(MATCH);
    }
    if n.op == 23 {
        let g = t.goals[i];
        let factor = Factor {
            x: g.x,
            mask: g.y,
            signed: false,
            negative: false,
        };
        let last = multiplication(
            a,
            factor,
            Accum {
                at: first,
                value: 0,
            },
            at,
        )?;
        if last.at != at {
            return Err(MATCH);
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(product(a@,unsigned(g.x,g.y),0,0,first as int,last)); }
    } else if matches!(n.op, 11 | 12 | 30 | 31) {
        let g = t.goals[i];
        division(a, g.op, g.x, g.y, first, at)?;
    } else if matches!(n.op, 9 | 10 | 33) {
        quaternion(a, t.goals[i], first, at)?;
    } else if n.op == 13 {
        crt(a, t.goals[i], first, at)?;
    } else if n.op == 14 {
        clock(a, t.goals[i], first, at)?;
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(group_ok(t,i,p as int,first as int,at as int));}
    Ok(at)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> schedule(t),
))]
pub(crate) fn check(t: Expected) -> Check<()> {
    if t.graph.len() != t.goals.len() {
        return Err(MATCH);
    }
    let mut i = 0;
    let mut p = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=t.graph.len()==t.goals.len(),p<=t.aux.len(),
            ordered(t,i as int,p as int) ==> schedule(t),
        decreases t.graph.len()-i,
    ))]
    while i < t.graph.len() {
        let end = group(t, i, p)?;
        #[cfg(verus_keep_ghost)]
        proof! {advance(t,i,p,end);}
        p = end;
        i += 1;
    }
    if p != t.aux.len() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ordered(t,i as int,p as int));}
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn options(a:Seq<App>,i:int,n:int,chosen:int)->bool {
    &&& 0<=i<a.len() && a[i].args@.len()==n && 0<=chosen<n
    &&& forall |k:int| 0<=k<n ==> ({
        let j=#[trigger] a[i].args@[k];
        j<i && a[j as int].args@.len()==0 && a[j as int].id==if k==chosen {0int} else {1int}
    })
}

spec fn digit(a:Seq<App>,i:int,s:Step,w:u32)->bool {
    let suffix=4*((s.a>>w)&1)+2*((s.b>>w)&1)+((s.incoming>>w)&1);
    let flag=if w==63 {s.overflow as int} else {((s.incoming>>(w+1))&1) as int};
    &&& w<64 && 0<=i<a.len()
    &&& a[i].id==(if s.sub {121int}else{113int})+suffix
    &&& options(a,i,4,2*((s.value>>w)&1)+flag)
}

pub(crate) open spec fn board(a:Seq<App>,root:int)->bool {
    0<=root<a.len() && a[root].id==2 && a[root].args@.len()==64
}

spec fn calculated(a:Seq<App>,root:int,s:Step,n:int)->bool {
    &&& board(a,root)
    &&& forall |k:int| 0<=k<n ==> ({
        let j=#[trigger] a[root].args@[k];
        j<root && digit(a,j as int,s,k as u32)
    })
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> options(a@,i as int,n as int,chosen as int),
))]
pub(crate) fn choices(a: &[App], i: usize, n: usize, chosen: usize) -> Check<()> {
    if i >= a.len() || a[i].args.len() != n || chosen >= n {
        return Err(MATCH);
    }
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<a.len(),a@[i as int].args@.len()==n,k<=n,
            forall |b:int| 0<=b<k ==> ({
                let j=#[trigger] a@[i as int].args@[b];
                j<i && a@[j as int].args@.len()==0 &&
                    a@[j as int].id==if b==chosen {0int}else{1int}
            }),
        decreases n-k,
    ))]
    while k < n {
        let j = a[i].args[k];
        if j >= i || !a[j].args.is_empty() || a[j].id != (k != chosen) as usize {
            return Err(MATCH);
        }
        k += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires crate::conversion::complete(*s),
    ensures r.is_ok() ==> calculated(a@,root as int,*s,64),
))]
fn calculate(a: &[App], root: usize, s: &Step) -> Check<()> {
    if root >= a.len() || a[root].id != 2 || a[root].args.len() != 64 {
        return Err(MATCH);
    }
    let base = if s.sub { 121 } else { 113 };
    let mut w = 0u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant w<=64, crate::conversion::complete(*s),
            base==if s.sub {121int}else{113int},calculated(a@,root as int,*s,w as int),
        decreases 64-w,
    ))]
    while w < 64 {
        let i = a[root].args[w as usize];
        let (suffix, index) = s.position(w).ok_or(MATCH)?;
        if i >= root || a[i].id != base + suffix as usize {
            return Err(MATCH);
        }
        choices(a, i, 4, index)?;
        #[cfg(verus_keep_ghost)]
        proof! {assert(digit(a@,i as int,*s,w));}
        w += 1;
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn wire(name:Seq<u8>,src:u64,w:u64)->bool {
    name==seq![114u8]+(crate::text::decimal(src)+(seq![119u8]+crate::text::decimal(w)))
}

spec fn referenced(names:Seq<Cursor>,a:Seq<App>,root:int,src:u64,value:u64,n:int)->bool {
    &&& board(a,root)
    &&& forall |k:int| 0<=k<n ==> ({
        let i=#[trigger] a[root].args@[k];
        let id=a[i as int].id;
        &&& i<root && id<names.len()
        &&& wire(names[id as int].0@,src,k as u64)
        &&& options(a,i as int,2,((value>>(k as u64))&1) as int)
    })
}

pub(crate) closed spec fn wired(t:Expected,j:int,a:Seq<App>,root:int)->bool {
    if 0<=j<t.aux@.len() {
        match t.aux@[j] {
            Aux::Calc(_,_,x,y,sub)=>exists |s:Step| s.a==x && s.b==y && s.sub==sub
                && crate::conversion::complete(s) && #[trigger] calculated(a,root,s,64),
            Aux::Link(i,k)=>{
                let node=t.graph@[i as int];
                let src=if k==0 {node.x} else if k==1 {node.y} else {node.z};
                &&& i<t.graph@.len() && k<3 && src<i && src<t.goals@.len()
                &&& referenced(t.names@,a,root,src,t.goals@[src as int].out,64)
            }
        }
    } else {result(t,(j-t.aux@.len()) as usize,a,root)}
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> wire(name.0@,src,w),
))]
pub(crate) fn wire_name(name: Cursor, src: u64, w: u64) -> Check<()> {
    let mut b = name;
    crate::text::eat(&mut b, &[b'r'])?;
    crate::text::number(&mut b, src)?;
    crate::text::eat(&mut b, &[b'w'])?;
    crate::text::number(&mut b, w)?;
    if !b.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(name.0@,seq![114u8]+(crate::text::decimal(src)
            +(seq![119u8]+crate::text::decimal(w)))));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> referenced(names@,a@,root as int,src,value,64),
))]
fn reference(names: &[Cursor], a: &[App], root: usize, src: u64, value: u64) -> Check<()> {
    if root >= a.len() || a[root].id != 2 || a[root].args.len() != 64 {
        return Err(MATCH);
    }
    let mut w = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant w<=64,referenced(names@,a@,root as int,src,value,w as int),
        decreases 64-w,
    ))]
    while w < 64 {
        let i = a[root].args[w];
        if i >= root || a[i].id >= names.len() {
            return Err(MATCH);
        }
        wire_name(names[a[i].id], src, w as u64)?;
        let bit = (value >> (w as u64)) & 1;
        #[cfg(verus_keep_ghost)]
        proof! {assert(bit<=1) by(bit_vector) requires bit==(value>>(w as u64))&1;}
        choices(a, i, 2, bit as usize)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(referenced(names@,a@,root as int,src,value,w+1));
        }
        w += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> wired(t,j as int,a@,root as int),
))]
pub(crate) fn columns(t: Expected, j: usize, a: &[App], root: usize) -> Check<()> {
    if j >= t.aux.len() {
        return output(t, j - t.aux.len(), a, root);
    }
    match t.aux[j] {
        Aux::Calc(_, _, x, y, sub) => {
            let s = word(x, y, sub);
            calculate(a, root, &s)?;
        }
        Aux::Link(i, k) => {
            if i >= t.graph.len() || k >= 3 {
                return Err(MATCH);
            }
            let node = t.graph[i];
            let src = if k == 0 {
                node.x
            } else if k == 1 {
                node.y
            } else {
                node.z
            };
            if src >= i as u64 || src >= t.goals.len() as u64 {
                return Err(MATCH);
            }
            reference(t.names, a, root, src, t.goals[src as usize].out)?;
        }
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn width(x:u64)->int
    decreases x,
{
    if x==0 {0} else {1+width((x/2) as u64)}
}

spec fn rounds(x:u64,y:u64)->int {
    if width(x)>width(y) {width(x)-width(y)+1} else {1}
}

spec fn operation(a:Seq<Aux>,p:int,x:u64,y:u64,sub:bool)->bool {
    &&& 0<=p<a.len()
    &&& match a[p] {
        Aux::Calc(_,_,l,r,s)=>x==l && y==r && s==sub,
        _=>false,
    }
}

// One trial subtraction, optional restore, and one quotient accumulation.
// The zero add is required even when the quotient digit is zero.
spec fn trials(a:Seq<Aux>,r:u64,q:u64,y:u64,k:int,p:int,end:int,inc:bool)->bool
    decreases k,
{
    if k<=0 {
        if inc {p+1==end && operation(a,p,r,1,false)} else {p==end}
    } else {
        let shift=(k-1) as u32;
        let d=y<<shift;
        let borrow=r<d;
        let next=if borrow {r} else {(r-d) as u64};
        let digit=if borrow {0u64} else {1u64<<shift};
        let add=if borrow {p+2} else {p+1};
        &&& k<=64 && add<end
        &&& operation(a,p,r,d,true)
        &&& borrow ==> operation(a,p+1,(0x10000000000000000+r-d) as u64,d,false)
        &&& operation(a,add,q,digit,false)
        &&& trials(a,next,((q+digit)%0x10000000000000000) as u64,y,k-1,add+1,end,inc)
    }
}

spec fn divided(a:Seq<Aux>,op:u64,x:u64,y:u64,p:int,end:int)->bool {
    let initial=if op<=12 {(x-1) as u64} else {x};
    &&& y>0
    &&& op<=12 ==> x>0 && operation(a,p,x,1,true)
    &&& trials(a,initial,0,y,rounds(initial,y),if op<=12 {p+1} else {p},end,op==12)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> r.unwrap()==width(x),
))]
fn bit_width(x: u64) -> Check<u32> {
    let mut w = 0;
    let mut z = x;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant w<=64,w+width(z)==width(x),
        decreases z,
    ))]
    while z != 0 {
        if w == 64 {
            return Err(MATCH);
        }
        z /= 2;
        w += 1;
    }
    Ok(w)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> operation(a@,p as int,x,y,sub),
))]
fn operation_at(a: &[Aux], p: usize, x: u64, y: u64, sub: bool) -> Check<()> {
    if p < a.len() {
        if let Aux::Calc(_, _, left, right, sign) = a[p] {
            if x == left && y == right && sign == sub {
                return Ok(());
            }
        }
    }
    Err(MATCH)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires first<=end<=a.len(),0<steps<=64,
    ensures res.is_ok() ==> first<=res.unwrap().at<=end &&
        trials(a@,x,0,y,steps as int,first as int,res.unwrap().at as int,inc),
))]
fn divide(
    a: &[Aux],
    x: u64,
    y: u64,
    steps: u32,
    first: usize,
    end: usize,
    inc: bool,
) -> Check<Accum> {
    let mut r = x;
    let mut q = 0u64;
    let mut p = first;
    let mut k = steps;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant first<=p<=end<=a.len(),k<=steps<=64,
            forall |stop:int| p<=stop<=end && #[trigger] trials(a@,r,q,y,k as int,p as int,stop,inc)
                ==> trials(a@,x,0,y,steps as int,first as int,stop,inc),
        decreases k,
    ))]
    while k > 0 {
        let d = y << (k - 1);
        let borrow = r < d;
        if end - p < (if borrow { 3 } else { 2 }) {
            return Err(MATCH);
        }
        operation_at(a, p, r, d, true)?;
        if borrow {
            let low = r.wrapping_sub(d);
            #[cfg(verus_keep_ghost)]
            proof! {assert(low==0x10000000000000000+r-d);}
            operation_at(a, p + 1, low, d, false)?;
        }
        let next = if borrow { r } else { r - d };
        let digit = if borrow { 0 } else { 1u64 << (k - 1) };
        let add = if borrow { p + 2 } else { p + 1 };
        operation_at(a, add, q, digit, false)?;
        let sum = q.wrapping_add(digit);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(sum==(q+digit)%0x10000000000000000);
            assert forall |stop:int| add+1<=stop<=end &&
                #[trigger] trials(a@,next,sum,y,k-1,add+1,stop,inc)
                implies trials(a@,x,0,y,steps as int,first as int,stop,inc) by {
                reveal_with_fuel(trials,2);
                assert(trials(a@,r,q,y,k as int,p as int,stop,inc));
            }
        }
        p = add + 1;
        k -= 1;
        q = sum;
        r = next;
    }
    if inc {
        if end == p {
            return Err(MATCH);
        }
        operation_at(a, p, r, 1, false)?;
    }
    let at = if inc { p + 1 } else { p };
    #[cfg(verus_keep_ghost)]
    proof! {assert(trials(a@,r,q,y,0,p as int,at as int,inc));}
    Ok(Accum { at, value: r })
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first<=end<=a.len(),
    ensures r.is_ok() ==> first<=r.unwrap().at<=end &&
        divided(a@,op,x,y,first as int,r.unwrap().at as int),
))]
fn division_prefix(a: &[Aux], op: u64, x: u64, y: u64, first: usize, end: usize) -> Check<Accum> {
    if y == 0 {
        return Err(MATCH);
    }
    let (initial, p) = if op <= 12 {
        if x == 0 || first == end {
            return Err(MATCH);
        }
        operation_at(a, first, x, 1, true)?;
        (x - 1, first + 1)
    } else {
        (x, first)
    };
    let m = bit_width(initial)?;
    let n = bit_width(y)?;
    if m > 64 || n == 0 {
        return Err(MATCH);
    }
    let steps = if m > n { m - n + 1 } else { 1 };
    divide(a, initial, y, steps, p, end, op == 12)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first<=end<=a.len(),
    ensures r.is_ok() ==> divided(a@,op,x,y,first as int,end as int),
))]
fn division(a: &[Aux], op: u64, x: u64, y: u64, first: usize, end: usize) -> Check<()> {
    if division_prefix(a, op, x, y, first, end)?.at != end {
        return Err(MATCH);
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn component(g:Goal,i:u64)->Factor {
    let j=i^g.z;
    let x=(g.x>>((16*(3-i)) as u64)) as i16;
    let y=(g.y>>((16*(3-j)) as u64)) & 65535;
    let reverse=i!=0 && j!=0 && (i==j || (i==1 && j==3) || (i==2 && j==1) || (i==3 && j==2));
    Factor {x:(x as i64) as u64,mask:y,signed:true,negative:reverse!=(g.op!=33 && i!=0)}
}

spec fn lanes(a:Seq<Aux>,g:Goal,i:u64,start:Accum,end:int)->bool
    decreases 4-i,
{
    if i>=4 {start.at==end}
    else {
        exists |next:Accum| start.at<=next.at<=end &&
            #[trigger] product(a,component(g,i),0,start.value,start.at as int,next)
            && lanes(a,g,(i+1) as u64,next,end)
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(f =>
    requires g.z<4,i<4,
    ensures f==component(g,i),
))]
fn lane(g: Goal, i: u64) -> Factor {
    let z = g.z;
    let j = i ^ z;
    #[cfg(verus_keep_ghost)]
    proof! {assert(j<4) by(bit_vector) requires i<4, z<4, j==i^z;}
    let x = (g.x >> (16 * (3 - i))) as i16;
    let mask = (g.y >> (16 * (3 - j))) & 65535;
    let reverse = i != 0
        && j != 0
        && (i == j || (i == 1 && j == 3) || (i == 2 && j == 1) || (i == 3 && j == 2));
    Factor {
        x: x as i64 as u64,
        mask,
        signed: true,
        negative: reverse != (g.op != 33 && i != 0),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first<=end<=a.len(),
    ensures r.is_ok() ==> g.z<4 && (g.op==9 ==> g.z==0) &&
        lanes(a@,g,0,Accum {at:first,value:0},end as int),
))]
fn quaternion(a: &[Aux], g: Goal, first: usize, end: usize) -> Check<()> {
    if g.z >= 4 || (g.op == 9 && g.z != 0) {
        return Err(MATCH);
    }
    let mut s = Accum {
        at: first,
        value: 0,
    };
    let mut i = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=4, g.z<4, s.at<=end<=a.len(),
            lanes(a@,g,i,s,end as int) ==> lanes(a@,g,0,Accum {at:first,value:0},end as int),
        decreases 4-i,
    ))]
    while i < 4 {
        let f = lane(g, i);
        let next = multiplication(a, f, s, end)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(lanes,2);
            if lanes(a@,g,(i+1) as u64,next,end as int) {
                assert(exists |t:Accum| s.at<=t.at<=end &&
                    #[trigger] product(a@,component(g,i),0,s.value,s.at as int,t)
                    && lanes(a@,g,(i+1) as u64,t,end as int));
                assert(lanes(a@,g,i,s,end as int));
            }
        }
        s = next;
        i += 1;
    }
    if s.at != end {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(lanes(a@,g,i,s,end as int));}
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn weighted(a:Seq<Aux>,g:Goal,first:int,end:int)->bool {
    &&& g.x<3 && g.y<4 && g.z<5
    &&& exists |x:Accum,y:Accum,z:Accum|
        #[trigger] product(a,unsigned(g.x,40),0,0,first,x)
        && #[trigger] product(a,unsigned(g.y,45),0,x.value,x.at as int,y)
        && #[trigger] product(a,unsigned(g.z,36),0,y.value,y.at as int,z)
        && divided(a,31,z.value,60,z.at as int,end)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first<=end<=a.len(),
    ensures r.is_ok() ==> weighted(a@,g,first as int,end as int),
))]
fn crt(a: &[Aux], g: Goal, first: usize, end: usize) -> Check<()> {
    if g.x >= 3 || g.y >= 4 || g.z >= 5 {
        return Err(MATCH);
    }
    let zero = Accum {
        at: first,
        value: 0,
    };
    let x = multiplication(
        a,
        Factor {
            x: g.x,
            mask: 40,
            signed: false,
            negative: false,
        },
        zero,
        end,
    )?;
    let y = multiplication(
        a,
        Factor {
            x: g.y,
            mask: 45,
            signed: false,
            negative: false,
        },
        x,
        end,
    )?;
    let z = multiplication(
        a,
        Factor {
            x: g.z,
            mask: 36,
            signed: false,
            negative: false,
        },
        y,
        end,
    )?;
    division(a, 31, z.value, 60, z.at, end)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(product(a@,unsigned(g.x,40),0,0,first as int,x));
        assert(product(a@,unsigned(g.y,45),0,x.value,x.at as int,y));
        assert(product(a@,unsigned(g.z,36),0,y.value,y.at as int,z));
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn ticks(a:Seq<Aux>,x:u64,y:u64,n:u64,p:int,end:int)->bool
    decreases y,
{
    if y==0 { p==end }
    else {
        n<u64::MAX && exists |at:int| p<=at<end && #[trigger] divided(a,31,x,y,p,at)
            && operation(a,at,n,1,false)
            && ticks(a,y,x%y,(n+1) as u64,at+1,end)
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first<=end<=a.len(),
    ensures r.is_ok() ==> g.y>0 && ticks(a@,g.x,g.y,0,first as int,end as int),
))]
fn clock(a: &[Aux], g: Goal, first: usize, end: usize) -> Check<()> {
    let mut x = g.x;
    let mut y = g.y;
    let mut p = first;
    let mut n = 0u64;
    if y == 0 {
        return Err(MATCH);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant first<=p<=end<=a.len(),g.y>0,
            ticks(a@,x,y,n,p as int,end as int) ==> ticks(a@,g.x,g.y,0,first as int,end as int),
        decreases y,
    ))]
    while y != 0 {
        let rem = division_prefix(a, 31, x, y, p, end)?;
        if rem.at >= end || rem.value != x % y || n == u64::MAX {
            return Err(MATCH);
        }
        operation_at(a, rem.at, n, 1, false)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            if ticks(a@,y,x%y,(n+1) as u64,rem.at+1,end as int) {
                reveal_with_fuel(ticks,2);
                assert(exists |at:int| p<=at<end && #[trigger] divided(a@,31,x,y,p as int,at)
                    && operation(a@,at,n,1,false)
                    && ticks(a@,y,x%y,(n+1) as u64,at+1,end as int));
                assert(ticks(a@,x,y,n,p as int,end as int));
            }
        }
        p = rem.at + 1;
        n += 1;
        x = y;
        y = rem.value;
    }
    if p != end {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ticks(a@,x,0,n,p as int,end as int));}
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn owner(x:Aux)->usize {
    match x {Aux::Link(i,_)=>i,Aux::Calc(i,_,_,_,_)=>i}
}

spec fn result_step(a:Seq<Aux>,i:usize,op:u64,end:int,s:Step)->bool {
    let rem=op==13 || op==31;
    let k=if rem {end-2} else {end-1};
    &&& 0<=k<end<=a.len()
    &&& end==a.len() || owner(a[end])>i
    &&& match a[end-1] { Aux::Calc(r,_,_,_,_)=>r==i, _=>false }
    &&& owner(a[k])==i && operation(a,k,s.a,s.b,s.sub)
    &&& crate::conversion::complete(s)
}

spec fn projection(b:Seq<u8>,sub:bool,d:int)->bool {
    let sign=if sub {seq![115u8,117u8,98u8]} else {seq![97u8,100u8,100u8]};
    b==seq![40u8,32u8]+sign+
        seq![(48+d/4) as u8,(48+d/2%2) as u8,(48+d%2) as u8]
        +seq![32u8,102u8,32u8,102u8,32u8,116u8,32u8,116u8,32u8,41u8]
}

spec fn projections(b:Seq<Cursor>,a:Seq<App>,root:int,s:Step,n:int)->bool {
    &&& board(a,root)
    &&& forall |k:int| 0<=k<n ==> ({
        let i=#[trigger] a[root].args@[k];
        let id=a[i as int].id;
        let w=k as u32;
        let d=4*((s.a>>w)&1)+2*((s.b>>w)&1)+((s.incoming>>w)&1);
        &&& i<root && 3<=id<b.len()+3
        &&& projection(b[id-3].0@,s.sub,d)
    })
}

spec fn result(t:Expected,i:usize,a:Seq<App>,root:int)->bool {
    &&& i<t.goals@.len()
    &&& crate::board::covered(t.goals@[i as int].op) ==> crate::board::checked(t,i,a,root,64)
    &&& t.goals@[i as int].op==7 || t.goals@[i as int].op==8 ==>
        crate::board::channel_result(t,i,a,root)
    &&& arithmetic(t.goals@[i as int].op) ==> ({
        let g=t.goals@[i as int];
        &&& referenced(t.names@,a,root,i as u64,g.out,64)
        &&& exists |end:int,s:Step| #[trigger] result_step(t.aux@,i,g.op,end,s)
            && g.out==s.value && projections(t.bodies@,a,root,s,64)
    })
}
}

// A scheduled row's last operation writes the answer, except for
// ordinary remainders, which precede the last quotient update.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> result_step(a@,i,op,r.unwrap().0 as int,r.unwrap().1),
))]
fn answer(a: &[Aux], i: usize, op: u64) -> Check<(usize, Step)> {
    let mut lo = 0;
    let mut end = a.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant lo<=end<=a.len(),end==a.len() || owner(a@[end as int])>i,
        decreases end-lo,
    ))]
    while lo < end {
        let m = lo + (end - lo) / 2;
        let row = match a[m] {
            Aux::Calc(r, _, _, _, _) => r,
            Aux::Link(r, _) => r,
        };
        if row <= i {
            lo = m + 1;
        } else {
            end = m;
        }
    }
    let back = if op == 13 || op == 31 { 2 } else { 1 };
    if end < back {
        return Err(MATCH);
    }
    match a[end - 1] {
        Aux::Calc(r, _, _, _, _) => {
            if r != i {
                return Err(MATCH);
            }
        }
        _ => return Err(MATCH),
    }
    if let Aux::Calc(r, _, x, y, sub) = a[end - back] {
        if r == i {
            return Ok((end, word(x, y, sub)));
        }
    }
    Err(MATCH)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires d<8,
    ensures r.is_ok() ==> projection(input.0@,sub,d as int),
))]
fn project(input: Cursor, sub: bool, d: u8) -> Check<()> {
    let mut b = input;
    crate::text::eat(&mut b, &[b'(', b' '])?;
    if sub {
        crate::text::eat(&mut b, &[b's', b'u', b'b'])?;
    } else {
        crate::text::eat(&mut b, &[b'a', b'd', b'd'])?;
    }
    crate::text::eat(&mut b, &[b'0' + d / 4, b'0' + d / 2 % 2, b'0' + d % 2])?;
    crate::text::eat(
        &mut b,
        &[b' ', b'f', b' ', b'f', b' ', b't', b' ', b't', b' ', b')'],
    )?;
    if !b.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let sign=if sub {seq![115u8,117u8,98u8]} else {seq![97u8,100u8,100u8]};
        assert(ext_equal(input.0@,seq![40u8,32u8]+sign+
            seq![(48+d/4) as u8,(48+d/2%2) as u8,(48+d%2) as u8]
            +seq![32u8,102u8,32u8,102u8,32u8,116u8,32u8,116u8,32u8,41u8]));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> result(t,i,a@,root as int),
))]
fn output(t: Expected, i: usize, a: &[App], root: usize) -> Check<()> {
    if i >= t.goals.len() {
        return Err(MATCH);
    }
    let g = t.goals[i];
    if matches!(g.op, 1..=6 | 15..=22 | 24..=29 | 32) {
        return crate::board::verify(t, i, a, root);
    }
    if matches!(g.op, 7 | 8) {
        return crate::board::channels(t, i, a, root);
    }
    if !matches!(g.op, 9..=14 | 23 | 30 | 31 | 33) {
        return Err(MATCH);
    }
    let (_end, s) = answer(t.aux, i, g.op)?;
    if g.out != s.value {
        return Err(MATCH);
    }
    reference(t.names, a, root, i as u64, g.out)?;
    let mut w = 0u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant w<=64,crate::conversion::complete(s),
            projections(t.bodies@,a@,root as int,s,w as int),
        decreases 64-w,
    ))]
    while w < 64 {
        let h = a[root].args[w as usize];
        if h >= root {
            return Err(MATCH);
        }
        let id = a[h].id;
        if id < 3 || id - 3 >= t.bodies.len() {
            return Err(MATCH);
        }
        let (d, _) = s.position(w).ok_or(MATCH)?;
        project(t.bodies[id - 3], s.sub, d)?;
        w += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(exists |end:int,st:Step| #[trigger] result_step(t.aux@,i,g.op,end,st)
            && g.out==st.value && projections(t.bodies@,a@,root as int,st,64));
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
use crate::derivation as k0;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{
    lemma_pow2_adds, lemma_pow2_pos, lemma_pow2_strictly_increases, lemma_pow2_unfold, pow2,
};

#[cfg(verus_keep_ghost)]
verus! {
// The value is derived from the actual operands at this position.
spec fn value(a:Seq<Aux>,p:int)->int {
    match a[p] {
        Aux::Calc(_,_,x,y,sub)=>
            (if sub {x+0x10000000000000000-y} else {x+y})%0x10000000000000000,
        _=>-1,
    }
}

proof fn width_bounds(x:u64)
    ensures 0<=width(x)<=64, x<pow2(width(x) as nat),
        x>0 ==> width(x)>0 && pow2(width(x) as nat)<=2*x,
    decreases x,
{
    if x>0 {
        width_bounds(x/2);
        lemma_pow2_unfold(width(x) as nat);
        if width(x)>65 {
            lemma_pow2_strictly_increases(64,(width(x)-1) as nat);
        }
    }
    vstd::arithmetic::power2::lemma2_to64();
}

proof fn alignment(x:u64,y:u64)
    requires y>0,
    ensures 1<=rounds(x,y)<=64, x<y*pow2(rounds(x,y) as nat),
        y*pow2((rounds(x,y)-1) as nat)<0x10000000000000000,
{
    width_bounds(x);
    width_bounds(y);
    let m=width(x) as nat;
    let n=width(y) as nat;
    let h=(rounds(x,y)-1) as nat;
    lemma_pow2_pos(h);
    lemma_pow2_adds(n,h);
    lemma_pow2_unfold(h+1);
    if m<n {lemma_pow2_strictly_increases(m,n);}
    if n+h<64 {lemma_pow2_strictly_increases(n+h,64);}
    vstd::arithmetic::power2::lemma2_to64();
    let b=pow2(n);
    let c=pow2(h);
    assert(y*c<b*c && b*c<=y*(2*c)) by(nonlinear_arith)
        requires y<b, b<=2*y, c>0;
}

proof fn shift_product(y:u64,h:u32)
    requires h<64, y>0, y*pow2(h as nat)<0x10000000000000000,
    ensures (y<<h)==y*pow2(h as nat), (1u64<<h)==pow2(h as nat),
{
    assert(pow2(h as nat)<=y*pow2(h as nat)) by(nonlinear_arith)
        requires y>0, pow2(h as nat)>=0;
    vstd::bits::lemma_u64_shl_is_mul(y,h as u64);
    vstd::bits::lemma_u64_shl_is_mul(1,h as u64);
    assert((y<<h)==(y<<(h as u64)) && (1u64<<h)==(1u64<<(h as u64))) by(bit_vector);
}

// At each trial, r + q*y is conserved and the new remainder is less
// than the current shifted divisor. The borrow branch restores r.
proof fn trial_values(a:Seq<Aux>,x:u64,r:u64,q:u64,y:u64,k:int,p:int,end:int,inc:bool)
    requires trials(a,r,q,y,k,p,end,inc), 1<=k<=64, y>0, x==q*y+r,
        r<y*pow2(k as nat), y*pow2((k-1) as nat)<0x10000000000000000,
    ensures ({
        let j=end-1-(inc as int);
        let u=value(a,j);
        let v=value(a,j-1);
        &&& 0<=u<=u64::MAX && 0<=v<y
        &&& x==u*y+v
        &&& inc ==> value(a,end-1)==v+1
    }),
    decreases k,
{
    let h=(k-1) as u32;
    let c=pow2(h as nat);
    shift_product(y,h);
    lemma_pow2_unfold(k as nat);
    let d=y<<h;
    assert(r<2*d) by(nonlinear_arith) requires d==y*c, r<y*(2*c);
    let next=if r<d {r} else {(r-d) as u64};
    let digit=if r<d {0u64} else {1u64<<h};
    let add=if r<d {p+2} else {p+1};
    assert(x==(q+digit)*y+next) by(nonlinear_arith)
        requires x==q*y+r, d==y*c,
            (r<d && digit==0 && next==r) || (r>=d && digit==c && next==r-d);
    assert(q+digit<=x) by(nonlinear_arith)
        requires x==(q+digit)*y+next, y>=1, next>=0, q+digit>=0;
    let sum=(q+digit) as u64;
    assert(trials(a,next,sum,y,k-1,add+1,end,inc));
    if k==1 {
        reveal_with_fuel(trials,2);
        assert(trials(a,next,sum,y,0,add+1,end,inc));
        assert(d==y) by(bit_vector) requires d==y<<h, h==0;
        assert(value(a,add)==sum);
        assert(value(a,add-1)==next);
        if inc {assert(value(a,add+1)==next+1);}
    } else {
        lemma_pow2_unfold(h as nat);
        let b=pow2((k-2) as nat);
        assert(y*b<=y*c) by(nonlinear_arith) requires y>0, c==2*b, b>=0;
        trial_values(a,x,next,sum,y,k-1,add+1,end,inc);
    }
}

proof fn divide_values(a:Seq<Aux>,op:u64,x:u64,y:u64,p:int,end:int)
    requires divided(a,op,x,y,p,end),
    ensures y>0, op<=12 ==> x>0,
        ({
            let j=end-1-((op==12) as int);
            let q=value(a,j);
            let r=value(a,j-1)+(if op<=12 {1int}else{0int});
            &&& 0<=q<=u64::MAX && 0<=r<=y
            &&& x==q*y+r
            &&& if op<=12 { r>0 } else { r<y }
            &&& op==12 ==> value(a,end-1)==r
        }),
{
    let initial=if op<=12 {(x-1) as u64} else {x};
    alignment(initial,y);
    trial_values(a,initial,initial,0,y,rounds(initial,y),if op<=12 {p+1} else {p},end,op==12);
}

proof fn clock_value(a:Seq<Aux>,x:u64,y:u64,n:u64,p:int,end:int)
    requires ticks(a,x,y,n,p,end), y>0,
    ensures value(a,end-1)==n+k0::divisions(x,y),
    decreases y,
{
    let at=choose |at:int| p<=at<end && #[trigger] divided(a,31,x,y,p,at)
        && operation(a,at,n,1,false) && ticks(a,y,x%y,(n+1) as u64,at+1,end);
    if x%y==0 {
        reveal_with_fuel(k0::divisions,2);
        reveal_with_fuel(ticks,2);
        assert(ticks(a,y,0,(n+1) as u64,at+1,end));
        assert(value(a,at)==n+1);
    } else {
        clock_value(a,y,x%y,(n+1) as u64,at+1,end);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn modulus()->int {0x10000000000000000}

// Bits still to be accumulated, with the high lane bit weighted negatively.
spec fn remaining(f:Factor,k:u32)->int {
    let w=if k<64 {((f.mask>>k)<<k) as int} else {0int};
    let v=if f.signed && f.mask>=32768 && k<=15 {w-65536} else {w};
    if f.negative {-v} else {v}
}

proof fn shift_mod(x:u64,k:u32)
    requires k<64,
    ensures x<<k == (x*(1u64<<k))%modulus(),
    decreases k,
{
    if k==0 {
        assert(x<<k==x && 1u64<<k==1) by(bit_vector) requires k==0;
    } else {
        let h=(k-1) as u32;
        shift_mod(x,h);
        assert((x<<k)==(2*(x<<h))%0x10000000000000000 && (1u64<<k)==2*(1u64<<h))
            by(bit_vector) requires 0<k<64, h==k-1;
        assert(x*(1u64<<k)==2*(x*(1u64<<h))) by(nonlinear_arith)
            requires (1u64<<k)==2*(1u64<<h);
    }
}

proof fn weight(f:Factor,k:u32)
    requires k<64, f.signed ==> f.mask<65536,
    ensures ({
        let m=remaining(f,k)-remaining(f,(k+1) as u32);
        if (f.mask>>k)&1==0 {m==0}
        else if f.negative != (f.signed && k==15) {m==0int-(1u64<<k)}
        else {m==(1u64<<k)}
    }),
{
    let y=f.mask;
    let h=(k+1) as u32;
    assert(((y>>k)<<k)==(if h==64 {0int} else {((y>>h)<<h) as int})
        +(if (y>>k)&1==0 {0int} else {(1u64<<k) as int})) by(bit_vector)
        requires k<64,h==k+1;
    if f.signed && k==15 {
        assert((1u64<<k)==32768 && (((y>>k)&1)==1)==(y>=32768) && (y>>k)&1<=1)
            by(bit_vector) requires y<65536,k==15;
    }
}

proof fn accumulate(f:Factor,k:u32,b:u64,next:u64)
    requires k<64, f.signed ==> f.mask<65536,
        (f.mask>>k)&1==1 || (f.mask==0 && k==0),
        ({
            let term=if f.mask==0 {0u64} else {f.x<<k};
            let sub=f.negative != (f.signed && k==15);
            next==(if sub {b+modulus()-term} else {b+term})%modulus()
        }),
    ensures (b+f.x*remaining(f,k))%modulus()==
        (next+f.x*remaining(f,(k+1) as u32))%modulus(),
{
    weight(f,k);
    shift_mod(f.x,k);
    let m=remaining(f,k);
    let n=remaining(f,(k+1) as u32);
    let d=m-n;
    let mask=f.mask;
    assert(f.x*m==f.x*n+f.x*d) by(nonlinear_arith) requires d==m-n;
    if mask==0 {
        assert((mask>>k)&1==0) by(bit_vector) requires mask==0;
    } else if f.negative != (f.signed && k==15) {
        assert(f.x*d==0int-f.x*(1u64<<k)) by(nonlinear_arith)
            requires d==0int-(1u64<<k);
    }
    assert(next==(b+f.x*d)%modulus());
}

proof fn product_value(a:Seq<Aux>,f:Factor,k:u32,b:u64,p:int,last:Accum)
    requires product(a,f,k,b,p,last), k<=64, f.signed ==> f.mask<65536,
    ensures last.value==(b+f.x*remaining(f,k))%modulus(),
        p<=last.at, p<last.at ==> value(a,last.at-1)==last.value,
        k==0 ==> p<last.at,
        p==last.at ==> b==last.value && remaining(f,k)==0,
    decreases 64-k,
{
    if k<64 {
        let h=(k+1) as u32;
        let mask=f.mask;
        if (f.mask>>k)&1==1 || (f.mask==0 && k==0) {
            let term=if f.mask==0 {0u64} else {f.x<<k};
            let sub=f.negative != (f.signed && k==15);
            let sum=if sub {b+modulus()-term} else {b+term};
            let next=(sum%modulus()) as u64;
            product_value(a,f,h,next,p+1,last);
            assert(value(a,p)==next);
            accumulate(f,k,b,next);
        } else {
            weight(f,k);
            assert((mask>>k)&1<=1) by(bit_vector);
            product_value(a,f,h,b,p,last);
            if k==0 {
                assert(((mask>>k)<<k)==mask) by(bit_vector) requires k==0;
                assert(remaining(f,k)!=0);
            }
        }
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn unsigned_value(a:Seq<Aux>,x:u64,y:u64,b:u64,p:int,last:Accum)
    requires product(a,unsigned(x,y),0,b,p,last),
    ensures value(a,last.at-1)==last.value, last.value==(b+x*y)%modulus(),
{
    assert((y>>0)<<0==y) by(bit_vector);
    product_value(a,unsigned(x,y),0,b,p,last);
}

proof fn crt_value(a:Seq<Aux>,g:Goal,p:int,end:int)
    requires weighted(a,g,p,end),
    ensures 0<=value(a,end-2)<60,
        value(a,end-2)%3==g.x, value(a,end-2)%4==g.y, value(a,end-2)%5==g.z,
{
    let (x,y,z)=choose |x:Accum,y:Accum,z:Accum|
        #[trigger] product(a,unsigned(g.x,40),0,0,p,x)
        && #[trigger] product(a,unsigned(g.y,45),0,x.value,x.at as int,y)
        && #[trigger] product(a,unsigned(g.z,36),0,y.value,y.at as int,z)
        && divided(a,31,z.value,60,z.at as int,end);
    unsigned_value(a,g.x,40,0,p,x);
    unsigned_value(a,g.y,45,x.value,x.at as int,y);
    unsigned_value(a,g.z,36,y.value,y.at as int,z);
    divide_values(a,31,z.value,60,z.at as int,end);
    assert(z.value==40*g.x+45*g.y+36*g.z);
}

proof fn signed_term(g:Goal,i:u64)
    requires i<4,g.z<4,
    ensures component(g,i).mask<65536,
        -1073741824<=k0::contribution(g,i)<=1073741824,
        (component(g,i).x*remaining(component(g,i),0))%modulus()
            ==k0::contribution(g,i)%modulus(),
{
    let z=g.z;
    let j=i^z;
    assert(j<4) by(bit_vector) requires i<4,z<4,j==i^z;
    let x=g.x>>((16*(3-i)) as u64);
    let y=g.y>>((16*(3-j)) as u64);
    k0::sign_extend(x);
    k0::sign_extend(y);
    let f=component(g,i);
    let l=k0::signed(g.x,i);
    let r=k0::signed(g.y,j);
    assert((y&65535)==y%65536 && (((y&65535)>>0)<<0)==(y&65535)) by(bit_vector);
    assert(((x as i16) as i64) as u64==((x as i16) as int)%0x10000000000000000) by(bit_vector);
    assert(f.x==l%modulus());
    assert(remaining(f,0)==if f.negative {-r} else {r});
    assert(-1073741824<=l*r<=1073741824) by(nonlinear_arith)
        requires -32768<=l<=32767, -32768<=r<=32767;
    let v=remaining(f,0);
    if f.negative {
        assert(l*v==0int-l*r) by(nonlinear_arith) requires v==0int-r;
    }
    assert(l*v==k0::contribution(g,i));
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(l,v,modulus());
}

proof fn lane_values(a:Seq<Aux>,g:Goal,i:u64,s:Accum,end:int)
    requires g.z<4, i<4, lanes(a,g,i,s,end),
        s.value==k0::partial(g,i)%modulus(),
        -1073741824*i<=k0::partial(g,i)<=1073741824*i,
    ensures value(a,end-1)==k0::partial(g,4)%modulus(),
        -4294967296<=k0::partial(g,4)<=4294967296,
    decreases 4-i,
{
    let j=(i+1) as u64;
    let t=choose |t:Accum| s.at<=t.at<=end &&
        #[trigger] product(a,component(g,i),0,s.value,s.at as int,t)
        && lanes(a,g,j,t,end);
    signed_term(g,i);
    product_value(a,component(g,i),0,s.value,s.at as int,t);
    assert(k0::partial(g,j)==k0::partial(g,i)+k0::contribution(g,i));
    assert(t.value==k0::partial(g,j)%modulus());
    if j==4 {
        reveal_with_fuel(lanes,2);
        assert(t.at==end);
    } else {
        lane_values(a,g,j,t,end);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
// A valid schedule cannot select an equal-valued operation from a
// neighboring row. Each group starts with zero to three reference checks.
proof fn member(t:Expected,i:usize,p:int,end:int,k:int)
    requires row(t,i,p,end), p<=k<end,
    ensures 0<=k<t.aux@.len(), owner(t.aux@[k])==i,
{
    let f=choose |f:int| #[trigger] group_ok(t,i,p,f,end);
    let a=t.aux@;
    let n=t.graph@[i as int];
    if k<f {
        assert(links(a,i,n,0,p,f));
        reveal_with_fuel(links,4);
    } else {
        assert(step_at(a,i,f,k));
    }
}

proof fn locate(t:Expected,j:int,p:int,i:usize,end:int)
    requires ordered(t,j,p), 0<=j<=i<t.graph@.len(),
        p<end<=t.aux@.len(), owner(t.aux@[end-1])==i,
        end==t.aux@.len() || owner(t.aux@[end])>i,
    ensures exists |b:int| #[trigger] row(t,i,b,end),
    decreases t.graph@.len()-j,
{
    let stop=choose |e:int| #[trigger] row(t,j as usize,p,e) && ordered(t,j+1,e);
    let f=choose |f:int| #[trigger] group_ok(t,j as usize,p,f,stop);
    if stop>=end {
        member(t,j as usize,p,stop,end-1);
        if stop>end {member(t,j as usize,p,stop,end);}
        assert(row(t,i,p,end));
    } else if j<i {
        locate(t,j+1,stop,i,end);
    } else {
        later(t,j+1,stop,end-1);
    }
}

proof fn later(t:Expected,j:int,p:int,k:int)
    requires ordered(t,j,p), 0<=j, p<=k<t.aux@.len(),
    ensures owner(t.aux@[k])>=j,
    decreases t.graph@.len()-j,
{
    assert(j<t.graph@.len());
    assert(t.graph.len()==t.graph@.len());
    let stop=choose |e:int| #[trigger] row(t,j as usize,p,e) && ordered(t,j+1,e);
    if k<stop {member(t,j as usize,p,stop,k);}
    else {later(t,j+1,stop,k);}
}

proof fn division_goal(a:Seq<Aux>,g:Goal,f:int,end:int)
    requires g.op==11 || g.op==12 || g.op==30 || g.op==31,
        divided(a,g.op,g.x,g.y,f,end), g.out==value(a,if g.op==31 {end-2} else {end-1}),
    ensures k0::division(g),
{
    divide_values(a,g.op,g.x,g.y,f,end);
    let j=end-1-((g.op==12) as int);
    let q=value(a,j) as u64;
    let r=(value(a,j-1)+(if g.op<=12 {1int}else{0int})) as u64;
    assert(k0::quotient_pair(g,q,r));
}

proof fn signed_result(v:u64,n:int)
    requires -4294967296<=n<=4294967296, v==n%modulus(),
    ensures (v as i64) as int==n,
{
    assert((v as i64) as int==if v>=0x8000000000000000 {v-0x10000000000000000} else {v as int})
        by(bit_vector);
}

proof fn arithmetic_goal(t:Expected,i:usize,p:int,end:int,s:Step)
    requires row(t,i,p,end), arithmetic(t.goals@[i as int].op),
        result_step(t.aux@,i,t.goals@[i as int].op,end,s), s.value==t.goals@[i as int].out,
    ensures k0::meaning(t.goals@[i as int]),
{
    let g=t.goals@[i as int];
    let a=t.aux@;
    let f=choose |f:int| #[trigger] group_ok(t,i,p,f,end);
    let k=if g.op==13 || g.op==31 {end-2} else {end-1};
    assert(g.out==value(a,k));
    reveal(k0::meaning);
    if g.op==23 {
        let last=choose |last:Accum| last.at==end &&
            #[trigger] product(a,unsigned(g.x,g.y),0,0,f,last);
        unsigned_value(a,g.x,g.y,0,f,last);
    } else if g.op==13 {
        crt_value(a,g,f,end);
    } else if g.op==14 {
        clock_value(a,g.x,g.y,0,f,end);
    } else if g.op==11 || g.op==12 || g.op==30 || g.op==31 {
        division_goal(a,g,f,end);
    } else {
        lane_values(a,g,0,Accum {at:f as usize,value:0},end);
        signed_result(g.out,k0::partial(g,4));
    }
}

proof fn input(t:Expected,j:int,p:int,i:usize)
    requires ordered(t,j,p), 0<=j<=i<t.graph@.len(),
    ensures t.graph@[i as int].op==t.goals@[i as int].op,
        k0::arity(t.goals@[i as int],t.graph@[i as int].refs),
        k0::inputs(t.goals@,i as int,t.graph@[i as int]),
    decreases i-j,
{
    let end=choose |e:int| #[trigger] row(t,j as usize,p,e) && ordered(t,j+1,e);
    if j<i {input(t,j+1,end,i);}
}

pub open spec fn judgment(t:Expected,i:int)->bool {
    let n=t.graph@[i];
    let g=t.goals@[i];
    &&& t.graph@.len()==t.goals@.len()
    &&& n.op==g.op && k0::inputs(t.goals@,i,n)
    &&& k0::arity(g,n.refs)
    &&& k0::meaning(g)
}

pub(crate) proof fn meaning(t:Expected,i:usize,a:Seq<App>,root:int)
    requires schedule(t), i<t.graph@.len(), wired(t,t.aux@.len()+i,a,root),
    ensures judgment(t,i as int),
{
    input(t,0,0,i);
    let g=t.goals@[i as int];
    assert(result(t,i,a,root));
    if g.op==7 || g.op==8 {crate::board::channel_meaning(t,i,a,root);}
    if crate::board::covered(g.op) {crate::board::meaning(t,i,a,root);}
    if !arithmetic(g.op) {return;}
    let (end,s)=choose |end:int,s:Step| #[trigger] result_step(t.aux@,i,g.op,end,s)
        && g.out==s.value && projections(t.bodies@,a,root,s,64);
    locate(t,0,0,i,end);
    let p=choose |p:int| #[trigger] row(t,i,p,end);
    arithmetic_goal(t,i,p,end,s);
}
}
