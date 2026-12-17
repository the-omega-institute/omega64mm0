//! Bind the auxiliary conversions to the program and the actual proof nodes.
use crate::conversion::{word, App, Step};
use crate::reader::Cursor;
use crate::text::{Aux, Expected};
use crate::unify::MATCH;
use crate::{binds, Node};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type Check<T> = Result<T, &'static str>;

#[cfg(verus_keep_ghost)]
verus! {
spec fn arithmetic(op:u64)->bool {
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

// Consume exactly the selected terms, including a zero add for y = 0.
spec fn product(a:Seq<Aux>,x:u64,y:u64,k:u32,acc:u64,p:int,end:int)->bool
    decreases 64-k,
{
    if k>=64 {p==end}
    else if (y>>k)&1==1 || (y==0 && k==0) {
        let term=if y==0 {0u64} else {x<<k};
        let sum=((acc+term)%0x10000000000000000) as u64;
        &&& 0<=p<end<=a.len()
        &&& match a[p] { Aux::Calc(_,_,left,right,sub)=>left==acc && right==term && !sub,_=>false }
        &&& product(a,x,y,(k+1) as u32,sum,p+1,end)
    } else {product(a,x,y,(k+1) as u32,acc,p,end)}
}

spec fn group_ok(t:Expected,i:usize,p:int,f:int,end:int)->bool {
    let g=t.goals@[i as int];
    &&& batch(t.aux@,i,t.graph@[i as int],p,f,end)
    &&& g.op==23 ==> product(t.aux@,g.x,g.y,0,0,f,end)
    &&& (g.op==11 || g.op==12 || g.op==30 || g.op==31) ==> divided(t.aux@,g.op,g.x,g.y,f,end)
}

spec fn row(t:Expected,i:usize,p:int,end:int)->bool {
    let g=t.goals@;
    let n=t.graph@[i as int];
    &&& i<t.graph@.len()==g.len()
    &&& n.op==g[i as int].op && 1<=n.op<=33 && n.refs<8
    &&& crate::derivation::inputs(g,i as int,n)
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
    requires first<=end<=a.len(),
    ensures r.is_ok() ==> product(a@,x,y,0,0,first as int,end as int),
))]
fn multiplication(a: &[Aux], x: u64, y: u64, first: usize, end: usize) -> Check<()> {
    let mut p = first;
    let mut acc = 0u64;
    let mut k = 0u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k<=64, first<=p<=end<=a.len(),
            product(a@,x,y,k,acc,p as int,end as int)
                ==> product(a@,x,y,0,0,first as int,end as int),
        decreases 64-k,
    ))]
    while k < 64 {
        if (y >> k) & 1 == 1 || (y == 0 && k == 0) {
            let term = if y == 0 { 0 } else { x << k };
            if p >= end {
                return Err(MATCH);
            }
            match a[p] {
                Aux::Calc(_, _, left, right, false) => {
                    if left != acc || right != term {
                        return Err(MATCH);
                    }
                }
                _ => return Err(MATCH),
            }
            let next = acc.wrapping_add(term);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(next==(acc+term)%0x10000000000000000);
                reveal_with_fuel(product,2);
                assert(product(a@,x,y,(k+1) as u32,next,p+1,end as int)
                    ==> product(a@,x,y,k,acc,p as int,end as int));
            }
            acc = next;
            p += 1;
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal_with_fuel(product,2);
                assert(product(a@,x,y,(k+1) as u32,acc,p as int,end as int)
                    ==> product(a@,x,y,k,acc,p as int,end as int));
            }
        }
        k += 1;
    }
    if p != end {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(product(a@,x,y,64,acc,p as int,end as int));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires p<=t.aux.len(),i<t.graph.len(),t.graph.len()==t.goals.len(),
    ensures r.is_ok() ==> p<=r.unwrap()<=t.aux.len() && row(t,i,p as int,r.unwrap() as int),
))]
fn group(t: Expected, i: usize, p: usize) -> Check<usize> {
    let n = t.graph[i];
    if n.op == 0 || n.op > 33 || !binds(t.goals, i, &n) {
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
        multiplication(a, g.x, g.y, first, at)?;
    } else if matches!(n.op, 11 | 12 | 30 | 31) {
        let g = t.goals[i];
        division(a, g.op, g.x, g.y, first, at)?;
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
spec fn options(a:Seq<App>,i:int,n:int,chosen:int)->bool {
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

spec fn board(a:Seq<App>,root:int)->bool {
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
fn choices(a: &[App], i: usize, n: usize, chosen: usize) -> Check<()> {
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
spec fn wire(name:Seq<u8>,src:u64,w:u64)->bool {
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
    } else {true}
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> wire(name.0@,src,w),
))]
fn wire_name(name: Cursor, src: u64, w: u64) -> Check<()> {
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
        return Ok(());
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
    ensures res.is_ok() ==> trials(a@,x,0,y,steps as int,first as int,end as int,inc),
))]
fn divide(a: &[Aux], x: u64, y: u64, steps: u32, first: usize, end: usize, inc: bool) -> Check<()> {
    let mut r = x;
    let mut q = 0u64;
    let mut p = first;
    let mut k = steps;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant p<=end<=a.len(),k<=steps<=64,
            trials(a@,r,q,y,k as int,p as int,end as int,inc)
                ==> trials(a@,x,0,y,steps as int,first as int,end as int,inc),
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
            reveal_with_fuel(trials,2);
            assert(trials(a@,next,sum,y,k-1,add+1,end as int,inc)
                ==> trials(a@,r,q,y,k as int,p as int,end as int,inc));
        }
        p = add + 1;
        k -= 1;
        q = sum;
        r = next;
    }
    if inc {
        if end - p != 1 {
            return Err(MATCH);
        }
        operation_at(a, p, r, 1, false)?;
    } else if p != end {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(trials(a@,r,q,y,0,p as int,end as int,inc));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first<=end<=a.len(),
    ensures r.is_ok() ==> divided(a@,op,x,y,first as int,end as int),
))]
fn division(a: &[Aux], op: u64, x: u64, y: u64, first: usize, end: usize) -> Check<()> {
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
