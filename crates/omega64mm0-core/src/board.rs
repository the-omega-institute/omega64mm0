//! Check the selector applications for filters, Boolean gates and shifts.
use crate::conversion::{filter_terms, App};
use crate::reader::Cursor;
use crate::text::{eat, number, Expected};
use crate::unify::MATCH;
use crate::witness::{choices, wire_name};
#[cfg(verus_keep_ghost)]
use crate::{conversion, derivation as k0, text, witness};
use crate::{Goal, Node};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type Check<T> = Result<T, &'static str>;

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn covered(op:u64)->bool {
    op==15 || op==19 || op==21 || 25<=op<=29
}

spec fn pin(x:u64,edge:bool,w:u64)->Seq<u8> {
    if edge {seq![114u8]+(text::decimal(x)+(seq![119u8]+text::decimal(w)))}
    else if w<64 && (x>>w)&1!=0 {seq![104u8,105u8,103u8,104u8]}
    else {seq![108u8,111u8,119u8]}
}

spec fn label(id:int)->Seq<u8> {
    let name=if id<9 {seq![109u8,101u8,101u8,116u8]}
        else if id<13 {seq![117u8,110u8,105u8,111u8,110u8]}
        else if id<17 {seq![120u8,111u8,114u8]}
        else if id<21 {seq![115u8,97u8,109u8,101u8]}
        else {seq![110u8,111u8,80u8,97u8,105u8,114u8]};
    name+seq![(48+(id-5)/2%2) as u8,(48+(id-5)%2) as u8]
}

spec fn prefix(x:Seq<u8>)->Seq<u8> {seq![40u8,32u8]+x+seq![32u8]}
spec fn leaf(x:Seq<u8>)->Seq<u8> {prefix(x)+seq![102u8,32u8,116u8,32u8,41u8]}
spec fn pair(x:Seq<u8>,u:Seq<u8>,v:Seq<u8>)->Seq<u8> {
    prefix(x)+u+seq![32u8]+v+seq![32u8,41u8]
}
spec fn half(x:Seq<u8>,id:int)->Seq<u8> {
    pair(x,leaf(label(id)),leaf(label(id+1)))
}
spec fn table(n:Node,w:u64,base:int)->Seq<u8> {
    let x=pin(n.x,n.refs&1!=0,w);
    let y=pin(n.y,n.refs&2!=0,w);
    pair(x,half(y,base),half(y,base+2))
}
spec fn chain(ids:[u8;6],k:int)->Seq<u8>
    decreases k,
{
    if k<=0 {leaf(pin(1,false,0))}
    else {
        let id=ids[k-1];
        let rest=chain(ids,k-1);
        if id==0 {rest} else {pair(label(id as int),seq![102u8],rest)}
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires w<=64,
    ensures r.is_ok() ==> old(b).0@==prefix(pin(x,edge,w))+final(b).0@,
))]
fn operand(b: &mut Cursor, x: u64, edge: bool, w: u64) -> Check<()> {
    eat(b, &[b'(', b' '])?;
    if edge {
        eat(b, &[b'r'])?;
        number(b, x)?;
        eat(b, &[b'w'])?;
        number(b, w)?;
    } else if w < 64 && (x >> w) & 1 != 0 {
        eat(b, &[b'h', b'i', b'g', b'h'])?;
    } else {
        eat(b, &[b'l', b'o', b'w'])?;
    }
    eat(b, &[b' '])?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(b).0@,prefix(pin(x,edge,w))+b.0@));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 5<=id<=24,
    ensures r.is_ok() ==> old(b).0@==prefix(label(id as int))+final(b).0@,
))]
fn gate(b: &mut Cursor, id: u8) -> Check<()> {
    eat(b, &[b'(', b' '])?;
    if id < 9 {
        eat(b, &[b'm', b'e', b'e', b't'])?;
    } else if id < 13 {
        eat(b, &[b'u', b'n', b'i', b'o', b'n'])?;
    } else if id < 17 {
        eat(b, &[b'x', b'o', b'r'])?;
    } else if id < 21 {
        eat(b, &[b's', b'a', b'm', b'e'])?;
    } else {
        eat(b, &[b'n', b'o', b'P', b'a', b'i', b'r'])?;
    }
    eat(b, &[b'0' + (id - 5) / 2 % 2, b'0' + (id - 5) % 2, b' '])?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(b).0@,prefix(label(id as int))+b.0@));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires w<64, 5<=id<=15,
    ensures r.is_ok() ==> old(b).0@==half(pin(n.y,n.refs&2!=0,w),id as int)+final(b).0@,
))]
fn branch(b: &mut Cursor, n: Node, w: u64, id: u8) -> Check<()> {
    operand(b, n.y, n.refs & 2 != 0, w)?;
    gate(b, id)?;
    eat(b, &[b'f', b' ', b't', b' ', b')', b' '])?;
    gate(b, id + 1)?;
    eat(b, &[b'f', b' ', b't', b' ', b')', b' ', b')'])?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(b).0@,half(pin(n.y,n.refs&2!=0,w),id as int)+b.0@));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires w<64,5<=id<=13,
    ensures r.is_ok() ==> body.0@==table(n,w,id as int),
))]
fn binary(body: Cursor, n: Node, w: u64, id: u8) -> Check<()> {
    let mut b = body;
    operand(&mut b, n.x, n.refs & 1 != 0, w)?;
    branch(&mut b, n, w, id)?;
    eat(&mut b, &[b' '])?;
    branch(&mut b, n, w, id + 2)?;
    eat(&mut b, &[b' ', b')'])?;
    if !b.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(body.0@,table(n,w,id as int)));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires k<=6, forall |j:int| 0<=j<6 ==> (#[trigger] ids[j]==0 || 17<=ids[j]<=24),
    ensures r.is_ok() ==> old(b).0@==chain(ids,k as int)+final(b).0@,
    decreases k,
))]
fn filter(b: &mut Cursor, ids: [u8; 6], k: usize) -> Check<()> {
    if k == 0 {
        operand(b, 1, false, 0)?;
        eat(b, &[b'f', b' ', b't', b' ', b')'])?;
    } else {
        let id = ids[k - 1];
        if id != 0 {
            gate(b, id)?;
            eat(b, &[b'f', b' '])?;
        }
        filter(b, ids, k - 1)?;
        if id != 0 {
            eat(b, &[b' ', b')'])?;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(b).0@,chain(ids,k as int)+b.0@));}
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn base(op:u64)->int {
    if op==26 {9int} else if op==27 {13int} else {5int}
}

spec fn gate_value(g:Goal,w:u64)->bool {
    let x=(g.x>>w)&1==1;
    let y=(g.y>>w)&1==1;
    if g.op==26 {x || y} else if g.op==27 {x!=y} else {x && y}
}

spec fn location(g:Goal,w:u64)->u64 {
    if g.op==28 {
        if w>=g.y {(w-g.y) as u64} else {64}
    } else if w+g.y<64 {(w+g.y) as u64} else {64}
}
spec fn shifted(n:Node,g:Goal,w:u64)->Seq<u8> {
    let h=location(g,w);
    leaf(pin(n.x,h<64 && n.refs&1!=0,h))
}

spec fn cell(g:Goal,w:u64)->bool {
    if g.op==15 || g.op==19 {
        (g.op==15 ==> g.x<64 && g.y & !g.x==0) && k0::at(g,w)
    } else {
        let v=if g.op==28 || g.op==29 {
            let h=location(g,w);
            h<64 && (g.x>>h)&1==1
        } else {gate_value(g,w)};
        &&& g.op==28 || g.op==29 ==> g.y<64
        &&& ((g.out>>w)&1==1)==v
    }
}

spec fn filtered(b:Seq<u8>,g:Goal,w:u64)->bool {
    exists |ids:[u8;6]| #[trigger] conversion::gates(ids,g.op,g.x,g.y,w)
        && b==chain(ids,6) && conversion::selected(ids)==((g.out>>w)&1==1)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r==conversion::passes(id),
))]
fn pass(id: u8) -> bool {
    matches!(id, 0 | 17 | 20..=23)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires g.op==15 || g.op==19, w<64,
    ensures r.is_ok() ==> filtered(body.0@,g,w) && cell(g,w),
))]
fn predicate(body: Cursor, g: Goal, w: u64) -> Check<()> {
    let ids = filter_terms(g.op, g.x, g.y, w).ok_or(MATCH)?;
    let mut b = body;
    filter(&mut b, ids, 6)?;
    let yes = pass(ids[0])
        && pass(ids[1])
        && pass(ids[2])
        && pass(ids[3])
        && pass(ids[4])
        && pass(ids[5]);
    if !b.0.is_empty() || yes != ((g.out >> w) & 1 == 1) {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(body.0@,chain(ids,6)));
        assert(conversion::gates(ids,g.op,g.x,g.y,w));
        assert(filtered(body.0@,g,w));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires g.op==28 || g.op==29, w<64,
    ensures r.is_ok() ==> body.0@==shifted(n,g,w) && cell(g,w),
))]
fn shift(body: Cursor, n: Node, g: Goal, w: u64) -> Check<()> {
    if g.y >= 64 {
        return Err(MATCH);
    }
    let h = if g.op == 28 {
        if w >= g.y {
            w - g.y
        } else {
            64
        }
    } else if w + g.y < 64 {
        w + g.y
    } else {
        64
    };
    let mut b = body;
    operand(&mut b, n.x, h < 64 && n.refs & 1 != 0, h)?;
    eat(&mut b, &[b'f', b' ', b't', b' ', b')'])?;
    let yes = h < 64 && (g.x >> h) & 1 == 1;
    if !b.0.is_empty() || yes != ((g.out >> w) & 1 == 1) {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(body.0@,shifted(n,g,w)));}
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn bit(t:Expected,i:usize,a:Seq<App>,j:int,w:u64)->bool {
    let n=t.graph@[i as int];
    let g=t.goals@[i as int];
    let id=a[j].id;
    let b=t.bodies@[id-3].0@;
    &&& 0<=j<a.len() && id<t.names@.len()
    &&& witness::options(a,j,2,((g.out>>w)&1) as int)
    &&& cell(g,w)
    &&& if 5<=id<=16 {
        &&& n.refs==0 && (g.op==21 || 25<=g.op<=27)
        &&& id==base(g.op)+2*((g.x>>w)&1)+((g.y>>w)&1)
    } else {
        &&& 3<=id<t.bodies@.len()+3
        &&& witness::wire(t.names@[id as int].0@,i as u64,w)
        &&& if g.op==15 || g.op==19 {filtered(b,g,w)}
            else if g.op==28 || g.op==29 {b==shifted(n,g,w)}
            else {b==table(n,w,base(g.op))}
    }
}

pub(crate) closed spec fn checked(t:Expected,i:usize,a:Seq<App>,root:int,limit:int)->bool {
    &&& i<t.graph@.len() && i<t.goals@.len()
    &&& witness::board(a,root)
    &&& forall |w:u64| w<limit ==> ({
        let j=#[trigger] a[root].args@[w as int];
        j<root && bit(t,i,a,j as int,w)
    })
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires g.op==21 || 25<=g.op<=27, w<64,
    ensures r.is_ok() ==> r.unwrap()==base(g.op) && cell(g,w),
))]
fn truth(g: Goal, w: u64) -> Check<u8> {
    let x = g.x >> w & 1 == 1;
    let y = g.y >> w & 1 == 1;
    let (base, yes) = match g.op {
        26 => (9, x || y),
        27 => (13, x != y),
        _ => (5, x && y),
    };
    if yes != (g.out >> w & 1 == 1) {
        return Err(MATCH);
    }
    Ok(base)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i<t.graph.len(),i<t.goals.len(),w<64,covered(t.goals@[i as int].op),
    ensures r.is_ok() ==> bit(t,i,a@,j as int,w),
))]
fn column(t: Expected, i: usize, a: &[App], j: usize, w: u64) -> Check<()> {
    let n = t.graph[i];
    let g = t.goals[i];
    if j >= a.len() || a[j].id >= t.names.len() {
        return Err(MATCH);
    }
    let id = a[j].id;
    let out = g.out;
    let v = out >> w & 1;
    #[cfg(verus_keep_ghost)]
    proof! {assert(v<=1) by(bit_vector) requires v==out>>w&1;}
    choices(a, j, 2, v as usize)?;
    if id >= 5 && id <= 16 {
        if n.refs != 0 || !matches!(g.op, 21 | 25..=27) {
            return Err(MATCH);
        }
        let base = truth(g, w)?;
        let x = g.x;
        let y = g.y;
        #[cfg(verus_keep_ghost)]
        proof! {assert(x>>w&1<=1 && y>>w&1<=1) by(bit_vector);}
        if id as u64 != base as u64 + 2 * (x >> w & 1) + (y >> w & 1) {
            return Err(MATCH);
        }
    } else {
        if id < 3 || id - 3 >= t.bodies.len() {
            return Err(MATCH);
        }
        wire_name(t.names[id], i as u64, w)?;
        let body = t.bodies[id - 3];
        match g.op {
            15 | 19 => predicate(body, g, w)?,
            28 | 29 => shift(body, n, g, w)?,
            _ => binary(body, n, w, truth(g, w)?)?,
        }
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i<t.goals.len(),covered(t.goals@[i as int].op),
    ensures r.is_ok() ==> checked(t,i,a@,root as int,64),
))]
pub(crate) fn verify(t: Expected, i: usize, a: &[App], root: usize) -> Check<()> {
    if i >= t.graph.len() || root >= a.len() || a[root].id != 2 || a[root].args.len() != 64 {
        return Err(MATCH);
    }
    let mut w = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant w<=64,checked(t,i,a@,root as int,w as int),covered(t.goals@[i as int].op),
        decreases 64-w,
    ))]
    while w < 64 {
        let j = a[root].args[w as usize];
        if j >= root {
            return Err(MATCH);
        }
        column(t, i, a, j, w)?;
        #[cfg(verus_keep_ghost)]
        proof! {assert(checked(t,i,a@,root as int,w+1));}
        w += 1;
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn cells(t:Expected,i:usize,a:Seq<App>,root:int,w:u64)
    requires checked(t,i,a,root,64), w<64,
    ensures cell(t.goals@[i as int],w),
{
    let j=a[root].args@[w as int];
    assert(bit(t,i,a,j as int,w));
}

proof fn shift_bit(x:u64,y:u64,w:u64,left:bool)
    requires w<64, y<64,
    ensures if left {
        (((x<<y)>>w)&1==1)==(w>=y && (x>>((w-y) as u64))&1==1)
    } else {
        (((x>>y)>>w)&1==1)==(w+y<64 && (x>>((w+y) as u64))&1==1)
    },
{
    if left {
        assert((((x<<y)>>w)&1==1)==(w>=y && (x>>((w-y) as u64))&1==1))
            by(bit_vector) requires w<64, y<64;
    } else {
        assert((((x>>y)>>w)&1==1)==(w+y<64 && (x>>((w+y) as u64))&1==1))
            by(bit_vector) requires w<64, y<64;
    }
}

pub(crate) proof fn meaning(t:Expected,i:usize,a:Seq<App>,root:int)
    requires checked(t,i,a,root,64), covered(t.goals@[i as int].op),
    ensures k0::meaning(t.goals@[i as int]),
{
    let d=t.goals@;
    let g=d[i as int];
    let x=g.x;
    let y=g.y;
    let op=g.op;
    reveal(k0::meaning);
    cells(t,i,a,root,0);
    if op==15 || op==19 {
        assert forall |w:u64| w<64 implies #[trigger] k0::at(g,w) by {
            cells(t,i,a,root,w);
        }
    } else {
        let mask=if op==26 {x|y} else if op==27 {x^y} else if op==28 {x<<y}
            else if op==29 {x>>y} else {x&y};
        assert forall |w:u64| w<64 implies
            (#[trigger] k0::member(d,i as int,w)==((mask>>w)&1==1)) by {
            cells(t,i,a,root,w);
            if op==28 || op==29 {
                shift_bit(x,y,w,op==28);
            } else {
                assert((((x&y)>>w)&1==1)==((x>>w)&1==1 && (y>>w)&1==1)) by(bit_vector);
                assert((((x|y)>>w)&1==1)==((x>>w)&1==1 || (y>>w)&1==1)) by(bit_vector);
                assert((((x^y)>>w)&1==1)==(((x>>w)&1==1)!=((y>>w)&1==1))) by(bit_vector);
            }
        }
        k0::exact_mask(d,i as int,mask);
    }
}
}
