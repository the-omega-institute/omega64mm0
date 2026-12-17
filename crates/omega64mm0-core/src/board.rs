//! Check selector applications for projections, filters, gates and shifts.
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
    mapped(op) || sum(op) || counted(op) || op==3 || op==15 || op==19 || op==21 || 25<=op<=29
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
spec fn table(n:Node,w:u64,v:u64,base:int)->Seq<u8> {
    let x=pin(n.x,n.refs&1!=0,w);
    let y=pin(n.y,n.refs&2!=0,v);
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
    requires valid(s), 5<=id<=15,
    ensures r.is_ok() ==> old(b).0@==half(name(s),id as int)+final(b).0@,
))]
fn branch(b: &mut Cursor, s: Signal, id: u8) -> Check<()> {
    start(b, s)?;
    gate(b, id)?;
    eat(b, &[b'f', b' ', b't', b' ', b')', b' '])?;
    gate(b, id + 1)?;
    eat(b, &[b'f', b' ', b't', b' ', b')', b' ', b')'])?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(b).0@,half(name(s),id as int)+b.0@));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires w<64,v<64,5<=id<=13,
    ensures r.is_ok() ==> body.0@==table(n,w,v,id as int),
))]
fn binary(body: Cursor, n: Node, w: u64, v: u64, id: u8) -> Check<()> {
    select(
        body,
        Signal::Pin(n.x, n.refs & 1 != 0, w),
        Signal::Pin(n.y, n.refs & 2 != 0, v),
        id,
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid(x),valid(y),5<=id<=13,
    ensures r.is_ok() ==> body.0@==pair(name(x),half(name(y),id as int),half(name(y),id+2)),
))]
fn select(body: Cursor, x: Signal, y: Signal, id: u8) -> Check<()> {
    let mut b = body;
    start(&mut b, x)?;
    branch(&mut b, y, id)?;
    eat(&mut b, &[b' '])?;
    branch(&mut b, y, id + 2)?;
    eat(&mut b, &[b' ', b')'])?;
    if !b.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(body.0@,pair(name(x),half(name(y),id as int),half(name(y),id+2))));}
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
    if sum(g.op) {sum_cell(g,w)}
    else if counted(g.op) {w==0 ==> k0::meaning(g)}
    else if mapped(g.op) {mapped_cell(g,w)}
    else if g.op==3 || g.op==15 || g.op==19 {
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
        &&& if sum(g.op) {sum_gates(t,i,w,id as int)}
            else if counted(g.op) {counter_gates(t,i,g,w,id as int)}
            else if mapped(g.op) {b==mapping(n,g.op,w)}
            else if g.op==3 {transpose_table(t,w) && b==transpose_body(n,w)}
            else if g.op==15 || g.op==19 {filtered(b,g,w)}
            else if g.op==28 || g.op==29 {b==shifted(n,g,w)}
            else {b==table(n,w,w,base(g.op))}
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
            1 | 2 | 5 | 16 | 18 | 20 => map_bit(body, n, g, w)?,
            3 => transpose(t, body, n, g, w)?,
            4 | 6 | 17 => counter(t, i, g, w, id)?,
            15 | 19 => predicate(body, g, w)?,
            22 | 24 | 32 => {
                if g.op != n.op {
                    return Err(MATCH);
                }
                add(t, i, g, w, id)?;
            }
            28 | 29 => shift(body, n, g, w)?,
            _ => binary(body, n, w, w, truth(g, w)?)?,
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
    if op==1 || op==2 || op==3 || op==15 || op==19 {
        assert forall |w:u64| w<64 implies #[trigger] k0::at(g,w) by {
            cells(t,i,a,root,w);
            if op==1 || op==2 {
                assert((x>>w&1!=0)==(x>>w&1==1)) by(bit_vector);
            }
        }
    } else if sum(op) {
        residue(g);
    } else if counted(op) {
        assert(k0::meaning(g));
    } else if mapped(op) {
        coordinates(t,i,a,root);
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

#[cfg(verus_keep_ghost)]
verus! {
spec fn moved(w:u64)->u64 {
    (8*(w%8)+w/8) as u64
}

spec fn trans_name(w:u64)->Seq<u8> {
    seq![116u8,114u8,97u8,110u8,115u8,112u8,111u8,115u8,101u8]+text::decimal(w)
}

spec fn arguments(n:Node,j:u64)->Seq<u8>
    decreases 64-j,
{
    if j>=64 {seq![32u8,41u8]}
    else {seq![32u8]+leaf(pin(n.x,n.refs&1!=0,j))+arguments(n,(j+1) as u64)}
}

spec fn transpose_table(t:Expected,w:u64)->bool {
    &&& 25+w<t.names@.len() && 22+w<t.bodies@.len()
    &&& t.names@[25+w].0@==trans_name(w)
    &&& t.bodies@[22+w].0@==seq![98u8]+text::decimal(moved(w))
}

spec fn transpose_body(n:Node,w:u64)->Seq<u8> {
    seq![40u8,32u8]+trans_name(w)+arguments(n,0)
}

proof fn prepend_input(n:Node,j:u64)
    requires j<64,
    ensures arguments(n,j)==seq![32u8]+leaf(pin(n.x,n.refs&1!=0,j))
        +arguments(n,(j+1) as u64),
{}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires w<64,
    ensures r.is_ok() ==> old(b).0@==trans_name(w)+final(b).0@,
))]
fn transpose_name(b: &mut Cursor, w: u64) -> Check<()> {
    eat(b, &[b't', b'r', b'a', b'n', b's', b'p', b'o', b's', b'e'])?;
    number(b, w)?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(b).0@,trans_name(w)+b.0@));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires w<64,
    ensures r.is_ok() ==> transpose_table(t,w) && r.unwrap()==moved(w),
))]
fn projection(t: Expected, w: u64) -> Check<u64> {
    let id = 25 + w as usize;
    if id >= t.names.len() || id - 3 >= t.bodies.len() {
        return Err(MATCH);
    }
    let mut name = t.names[id];
    let mut body = t.bodies[id - 3];
    transpose_name(&mut name, w)?;
    let h = 8 * (w % 8) + w / 8;
    eat(&mut body, &[b'b'])?;
    number(&mut body, h)?;
    if !name.0.is_empty() || !body.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(t.names@[25+w].0@,trans_name(w)));
        assert(ext_equal(t.bodies@[22+w].0@,seq![98u8]+text::decimal(moved(w))));
    }
    Ok(h)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires g.op==3,w<64,
    ensures r.is_ok() ==> k0::at(g,w) && transpose_table(t,w)
        && body.0@==transpose_body(n,w),
))]
fn transpose(t: Expected, body: Cursor, n: Node, g: Goal, w: u64) -> Check<()> {
    let h = projection(t, w)?;
    if ((g.out >> w) & 1 == 1) != ((g.x >> h) & 1 != 0) {
        return Err(MATCH);
    }
    let mut b = body;
    eat(&mut b, &[b'(', b' '])?;
    transpose_name(&mut b, w)?;
    let mut j = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j<=64,b.0@==arguments(n,j) ==> body.0@==transpose_body(n,w),
        decreases 64-j,
    ))]
    while j < 64 {
        #[cfg(verus_keep_ghost)]
        let before = b;
        eat(&mut b, &[b' '])?;
        operand(&mut b, n.x, n.refs & 1 != 0, j)?;
        eat(&mut b, &[b'f', b' ', b't', b' ', b')'])?;
        #[cfg(verus_keep_ghost)]
        proof! {
            prepend_input(n,j);
            if b.0@==arguments(n,(j+1) as u64) {
                assert(ext_equal(before.0@,arguments(n,j)));
            }
        }
        j += 1;
    }
    #[cfg(verus_keep_ghost)]
    let tail = b;
    eat(&mut b, &[b' ', b')'])?;
    if !b.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(tail.0@,arguments(n,64)));}
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn mapped(op:u64)->bool {
    op==1 || op==2 || op==5 || op==16 || op==18 || op==20
}

spec fn keep(op:u64,w:u64)->bool {
    if op==1 {w/8==w%8}
    else if op==2 {w/8!=w%8}
    else if op==20 {w<60 && w%6>=3}
    else {w<6}
}

spec fn duplicate(n:Node)->Node {
    Node {op:n.op,refs:if n.refs&1!=0 {3u64} else {0u64},x:n.x,y:n.x,z:n.z}
}

spec fn mapping(n:Node,op:u64,w:u64)->Seq<u8> {
    if op==16 && 3<=w<6 {table(n,(w-3) as u64,(w-3) as u64,13)}
    else if op==18 && w<3 {table(duplicate(n),w,(w+3) as u64,13)}
    else if op==5 {
        if w<6 {leaf(pin(n.y,n.refs&2!=0,w))}
        else if w<60 {leaf(pin(n.x,n.refs&1!=0,(w-6) as u64))}
        else if w==63 {prefix(pin(n.x,n.refs&1!=0,w))+seq![116u8,32u8,102u8,32u8,41u8]}
        else {leaf(pin(n.x,n.refs&1!=0,w))}
    } else if keep(op,w) {leaf(pin(n.x,n.refs&1!=0,w))}
    else {leaf(pin(0,false,0))}
}

spec fn set(x:u64,w:u64)->bool {(x>>w)&1==1}

spec fn image(g:Goal,w:u64)->bool {
    let x=g.x;
    let y=g.y;
    let op=g.op;
    if op==16 && 3<=w<6 {set(x,(w-3) as u64)!=set(y,(w-3) as u64)}
    else if op==18 && w<3 {set(x,w)!=set(x,(w+3) as u64)}
    else if op==5 {
        if w<6 {set(y,w)}
        else if w<60 {set(x,(w-6) as u64)}
        else {set(x,w)!=(w==63)}
    } else {keep(op,w) && set(x,w)}
}

spec fn mapped_cell(g:Goal,w:u64)->bool {
    &&& g.op==5 ==> g.y<64
    &&& g.op==16 ==> g.x<8 && g.y<8
    &&& g.op==18 ==> g.x<64
    &&& set(g.out,w)==image(g,w)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires w<64, mapped(g.op),
    ensures r.is_ok() ==> body.0@==mapping(n,g.op,w) && mapped_cell(g,w),
))]
fn map_bit(body: Cursor, n: Node, g: Goal, w: u64) -> Check<()> {
    let op = g.op;
    if (op == 5 && g.y >= 64) || (op == 16 && (g.x >= 8 || g.y >= 8)) || (op == 18 && g.x >= 64) {
        return Err(MATCH);
    }
    let edge = n.refs & 1 != 0;
    let value = if op == 16 && w >= 3 && w < 6 {
        let k = w - 3;
        binary(body, n, k, k, 13)?;
        (g.x >> k & 1 == 1) != (g.y >> k & 1 == 1)
    } else if op == 18 && w < 3 {
        let both = Node {
            op,
            refs: if edge { 3 } else { 0 },
            x: n.x,
            y: n.x,
            z: n.z,
        };
        binary(body, both, w, w + 3, 13)?;
        (g.x >> w & 1 == 1) != (g.x >> (w + 3) & 1 == 1)
    } else {
        let mut b = body;
        let bit = if op == 5 {
            if w < 6 {
                operand(&mut b, n.y, n.refs & 2 != 0, w)?;
                g.y >> w & 1 == 1
            } else {
                let h = if w < 60 { w - 6 } else { w };
                operand(&mut b, n.x, edge, h)?;
                g.x >> h & 1 == 1
            }
        } else {
            let keep = match op {
                1 => w / 8 == w % 8,
                2 => w / 8 != w % 8,
                20 => w < 60 && w % 6 >= 3,
                _ => w < 6,
            };
            if keep {
                operand(&mut b, n.x, edge, w)?;
            } else {
                operand(&mut b, 0, false, 0)?;
            }
            keep && g.x >> w & 1 == 1
        };
        let invert = op == 5 && w == 63;
        if invert {
            eat(&mut b, &[b't', b' ', b'f', b' ', b')'])?;
        } else {
            eat(&mut b, &[b'f', b' ', b't', b' ', b')'])?;
        }
        if !b.0.is_empty() {
            return Err(MATCH);
        }
        #[cfg(verus_keep_ghost)]
        proof! {assert(ext_equal(body.0@,mapping(n,g.op,w)));}
        bit != invert
    };
    if value != (g.out >> w & 1 == 1) {
        return Err(MATCH);
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn packed(g:Goal)->u64 {
    let x=g.x;
    if g.op==5 {((x&0xf000000000000000)^0x8000000000000000) | ((x<<6)&0x0fffffffffffffff) | g.y}
    else if g.op==16 {x | ((x^g.y)<<3)}
    else if g.op==18 {x^(x>>3)}
    else {x&0x0e38e38e38e38e38}
}

proof fn packed_bit(g:Goal,w:u64)
    requires w<64, mapped_cell(g,w), g.op==5 || g.op==16 || g.op==18 || g.op==20,
    ensures set(packed(g),w)==image(g,w),
{
    let x=g.x;
    let y=g.y;
    let v=packed(g);
    if g.op==5 {
        assert(((v>>w)&1==1)==if w<6 {(y>>w)&1==1}
            else if w<60 {(x>>((w-6) as u64))&1==1}
            else {((x>>w)&1==1)!=(w==63)}) by(bit_vector)
            requires w<64,y<64,
                v==(((x&0xf000000000000000)^0x8000000000000000)|((x<<6)&0x0fffffffffffffff)|y);
    } else if g.op==16 {
        assert(((v>>w)&1==1)==if 3<=w<6 {
            ((x>>((w-3) as u64))&1==1)!=((y>>((w-3) as u64))&1==1)
        } else {w<6 && (x>>w)&1==1}) by(bit_vector)
            requires x<8,y<8,w<64,v==(x|((x^y)<<3));
    } else if g.op==18 {
        assert(((v>>w)&1==1)==if w<3 {
            ((x>>w)&1==1)!=((x>>((w+3) as u64))&1==1)
        } else {w<6 && (x>>w)&1==1}) by(bit_vector)
            requires x<64,w<64,v==(x^(x>>3));
    } else {
        assert(((v>>w)&1==1)==(w<60 && w%6>=3 && (x>>w)&1==1)) by(bit_vector)
            requires w<64,v==(x&0x0e38e38e38e38e38);
    }
}

proof fn coordinates(t:Expected,i:usize,a:Seq<App>,root:int)
    requires checked(t,i,a,root,64), mapped(t.goals@[i as int].op),
        t.goals@[i as int].op!=1,t.goals@[i as int].op!=2,
    ensures k0::meaning(t.goals@[i as int]),
{
    let g=t.goals@[i as int];
    let v=packed(g);
    let x=g.x;
    let y=g.y;
    assert forall |w:u64| w<64 implies
        (#[trigger] k0::member(t.goals@,i as int,w)==((v>>w)&1==1)) by {
        cells(t,i,a,root,w);
        packed_bit(g,w);
    }
    k0::exact_mask(t.goals@,i as int,v);
    cells(t,i,a,root,0);
    reveal(k0::meaning);
    if g.op==5 {
        assert(v%64==y && v>>60==((x>>60)^8)
            && (v>>6)%0x40000000000000==x%0x40000000000000) by(bit_vector)
            requires y<64,
                v==(((x&0xf000000000000000)^0x8000000000000000)|((x<<6)&0x0fffffffffffffff)|y);
    } else if g.op==16 {
        assert(v<64 && v%8==x && v/8==(x^y)) by(bit_vector)
            requires x<8,y<8,v==(x|((x^y)<<3));
    } else if g.op==18 {
        assert(v/8==x/8 && v%8==((x%8)^(x/8))) by(bit_vector)
            requires x<64,v==(x^(x>>3));
    } else {
        assert(v>>60==0) by(bit_vector) requires v==(x&0x0e38e38e38e38e38);
        assert forall |j:u32| j<10 implies #[trigger] k0::kept(g,j) by {
            let h=(6*j) as u32;
            assert((v>>h)%64==((x>>h)%64)/8*8) by(bit_vector)
                requires j<10,h==6*j,v==(x&0x0e38e38e38e38e38);
        }
    }
}
}

#[derive(Clone, Copy)]
enum Signal {
    Pin(u64, bool, u64),
    Inverse(usize, u64),
    Parity(usize, u64),
    Carry(usize, u64),
    Nonzero(usize, u64),
    Zero(usize, u64),
    Count(usize, u64),
    Lane(u8, usize, u64),
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn indexed(tag:Seq<u8>,i:usize,w:u64)->Seq<u8> {
    tag+text::decimal(i as u64)+seq![119u8]+text::decimal(w)
}

spec fn name(s:Signal)->Seq<u8> {
    match s {
        Signal::Pin(x,r,w)=>pin(x,r,w),
        Signal::Inverse(i,w)=>indexed(seq![105u8,110u8,118u8],i,w),
        Signal::Parity(i,w)=>indexed(seq![112u8,97u8,114u8],i,w),
        Signal::Carry(i,w)=>indexed(seq![99u8,97u8,114u8,114u8,121u8],i,w),
        Signal::Nonzero(i,j)=>seq![110u8,122u8]+text::decimal(i as u64)+seq![100u8]+text::decimal(j),
        Signal::Zero(i,j)=>seq![122u8,101u8,114u8,111u8]+text::decimal(i as u64)+seq![100u8]+text::decimal(j),
        Signal::Count(i,j)=>seq![99u8,116u8]+text::decimal(i as u64)+seq![110u8]+text::decimal(j),
        Signal::Lane(tag,i,j)=>seq![tag]+text::decimal(i as u64)+seq![if tag==109 {108u8}else{119u8}]+text::decimal(j),
    }
}

spec fn named(s:Signal)->bool {
    match s {Signal::Pin(_,_,_)=>false,_=>true}
}
spec fn valid(s:Signal)->bool {
    match s {Signal::Pin(_,_,w)=>w<=64,_=>true}
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> old(b).0@==tag@+text::decimal(row as u64)+seq![sep]+text::decimal(w)+final(b).0@,
))]
fn indexed_name(b: &mut Cursor, tag: &[u8], row: usize, sep: u8, w: u64) -> Check<()> {
    eat(b, tag)?;
    number(b, row as u64)?;
    eat(b, &[sep])?;
    number(b, w)?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(b).0@,tag@+text::decimal(row as u64)+seq![sep]+text::decimal(w)+b.0@));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires named(s),
    ensures r.is_ok() ==> old(b).0@==name(s)+final(b).0@,
))]
fn identifier(b: &mut Cursor, s: Signal) -> Check<()> {
    match s {
        Signal::Inverse(i, w) => indexed_name(b, &[b'i', b'n', b'v'], i, b'w', w),
        Signal::Parity(i, w) => indexed_name(b, &[b'p', b'a', b'r'], i, b'w', w),
        Signal::Carry(i, w) => indexed_name(b, &[b'c', b'a', b'r', b'r', b'y'], i, b'w', w),
        Signal::Nonzero(i, j) => indexed_name(b, &[b'n', b'z'], i, b'd', j),
        Signal::Zero(i, j) => indexed_name(b, &[b'z', b'e', b'r', b'o'], i, b'd', j),
        Signal::Count(i, j) => indexed_name(b, &[b'c', b't'], i, b'n', j),
        Signal::Lane(tag, i, j) => {
            indexed_name(b, &[tag], i, if tag == b'm' { b'l' } else { b'w' }, j)
        }
        Signal::Pin(_, _, _) => Err(MATCH),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid(s),
    ensures r.is_ok() ==> old(b).0@==prefix(name(s))+final(b).0@,
))]
fn start(b: &mut Cursor, s: Signal) -> Check<()> {
    if let Signal::Pin(x, edge, w) = s {
        return operand(b, x, edge, w);
    }
    eat(b, &[b'(', b' '])?;
    identifier(b, s)?;
    eat(b, &[b' '])?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(b).0@,prefix(name(s))+b.0@));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires named(s),
    ensures r.is_ok() ==> id<t.names@.len() && 3<=id<t.bodies@.len()+3 &&
        t.names@[id as int].0@==name(s) && r.unwrap()==t.bodies@[id-3],
))]
fn definition<'a>(t: Expected<'a>, id: usize, s: Signal) -> Check<Cursor<'a>> {
    if id >= t.names.len() || id < 3 || id - 3 >= t.bodies.len() {
        return Err(MATCH);
    }
    let mut b = t.names[id];
    identifier(&mut b, s)?;
    if !b.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(t.names@[id as int].0@,name(s)));}
    Ok(t.bodies[id - 3])
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn sum(op:u64)->bool {op==22 || op==24 || op==32}

spec fn left(n:Node,w:u64)->Signal {
    if n.op==32 {Signal::Pin(0,false,0)} else {Signal::Pin(n.x,n.refs&1!=0,w)}
}

spec fn right(n:Node,w:u64)->Signal {
    if n.op==32 {Signal::Pin(n.x,n.refs&1!=0,w)} else {Signal::Pin(n.y,n.refs&2!=0,w)}
}

spec fn initial(sub:bool,w:u64,i:usize)->Signal {
    if w==0 {Signal::Pin(sub as u64,false,0)} else {Signal::Carry(i,(w-1) as u64)}
}

spec fn xor_gate(x:Signal,y:Signal)->Seq<u8> {
    pair(name(x),half(name(y),13),half(name(y),15))
}

spec fn gate_at(t:Expected,id:int,s:Signal,body:Seq<u8>)->bool {
    &&& 3<=id<t.names@.len() && id-3<t.bodies@.len()
    &&& t.names@[id].0@==name(s) && t.bodies@[id-3].0@==body
}

spec fn sum_gates(t:Expected,i:usize,w:u64,id:int)->bool {
    let n=t.graph@[i as int];
    let sub=n.op!=22;
    let x=left(n,w);
    let y=right(n,w);
    let inv=Signal::Inverse(i,w);
    let par=Signal::Parity(i,w);
    let carry=initial(sub,w,i);
    let k=if w==63 {id-1} else {id-2};
    &&& sub ==> gate_at(t,k-1,inv,prefix(name(y))+seq![116u8,32u8,102u8,32u8,41u8])
    &&& gate_at(t,k,par,xor_gate(x,if sub {inv} else {y}))
    &&& w<63 ==> gate_at(t,k+1,Signal::Carry(i,w),pair(name(par),leaf(name(x)),leaf(name(carry))))
    &&& t.bodies@[id-3].0@==xor_gate(par,carry)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid(x),valid(carry),
    ensures r.is_ok() ==> b0.0@==pair(name(Signal::Parity(i,w)),leaf(name(x)),leaf(name(carry))),
))]
fn propagate(b0: Cursor, i: usize, w: u64, x: Signal, carry: Signal) -> Check<()> {
    let mut b = b0;
    start(&mut b, Signal::Parity(i, w))?;
    start(&mut b, x)?;
    eat(&mut b, &[b'f', b' ', b't', b' ', b')', b' '])?;
    start(&mut b, carry)?;
    eat(&mut b, &[b'f', b' ', b't', b' ', b')', b' ', b')'])?;
    if !b.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(b0.0@,pair(name(Signal::Parity(i,w)),leaf(name(x)),leaf(name(carry)))));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid(y),
    ensures r.is_ok() ==> b0.0@==prefix(name(y))+seq![116u8,32u8,102u8,32u8,41u8],
))]
fn invert(b0: Cursor, y: Signal) -> Check<()> {
    let mut b = b0;
    start(&mut b, y)?;
    eat(&mut b, &[b't', b' ', b'f', b' ', b')'])?;
    if !b.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(b0.0@,prefix(name(y))+seq![116u8,32u8,102u8,32u8,41u8]));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i<t.graph.len(), w<64, 3<=id<t.bodies.len()+3,
    ensures r.is_ok() ==> sum_gates(t,i,w,id as int),
))]
fn sum_wires(t: Expected, i: usize, w: u64, id: usize) -> Check<()> {
    let n = t.graph[i];
    let sub = n.op != 22;
    let a = Signal::Pin(n.x, n.refs & 1 != 0, w);
    let b = Signal::Pin(n.y, n.refs & 2 != 0, w);
    let (x, y) = if n.op == 32 {
        (Signal::Pin(0, false, 0), a)
    } else {
        (a, b)
    };
    let carry = if w == 0 {
        Signal::Pin(sub as u64, false, 0)
    } else {
        Signal::Carry(i, w - 1)
    };
    let k = if w == 63 { id - 1 } else { id - 2 };
    let par = Signal::Parity(i, w);
    let second = if sub {
        let inv = Signal::Inverse(i, w);
        invert(definition(t, k - 1, inv)?, y)?;
        inv
    } else {
        y
    };
    select(definition(t, k, par)?, x, second, 13)?;
    if w < 63 {
        propagate(definition(t, k + 1, Signal::Carry(i, w))?, i, w, x, carry)?;
    }
    select(t.bodies[id - 3], par, carry, 13)
}

#[cfg(verus_keep_ghost)]
verus! {
// A subtractor inverts the right operand. Its physical carry is the
// complement of the borrow recorded by the word witness.
spec fn circuit(s:conversion::Step,w:u64)->bool {
    let x=set(s.a,w);
    let y=set(s.b,w)!=s.sub;
    let c=set(s.incoming,w)!=s.sub;
    let p=x!=y;
    let next=if w==63 {s.overflow} else {set(s.incoming,(w+1) as u64)};
    &&& w==0 ==> c==s.sub
    &&& set(s.value,w)==(p!=c)
    &&& (next!=s.sub)==(if p {c} else {x})
}

spec fn sum_cell(g:Goal,w:u64)->bool {
    exists |s:conversion::Step| #[trigger] conversion::complete(s)
        && s.a==(if g.op==32 {0u64}else{g.x})
        && s.b==(if g.op==32 {g.x}else{g.y})
        && s.sub==(g.op!=22) && s.value==g.out && circuit(s,w)
}

proof fn carry(s:conversion::Step,w:u64)
    requires conversion::complete(s),w<64,
    ensures circuit(s,w),
{
    let a=s.a;
    let b=s.b;
    let v=s.value;
    let sub=s.sub;
    let z=s.incoming;
    let f=conversion::next_flags(s);
    let x=set(a,w);
    let y=set(b,w)!=sub;
    let c=set(z,w)!=sub;
    assert(w==0 ==> c==sub) by(bit_vector)
        requires z&1==0,c==(((z>>w)&1==1)!=sub);
    assert(((v>>w)&1==1)==((x!=y)!=c)) by(bit_vector)
        requires z==a^b^v,w<64,x==((a>>w)&1==1),y==(((b>>w)&1==1)!=sub),
            c==(((z>>w)&1==1)!=sub);
    assert((((f>>w)&1==1)!=sub)==(if x!=y {c} else {x})) by(bit_vector)
        requires w<64,x==((a>>w)&1==1),y==(((b>>w)&1==1)!=sub),c==(((z>>w)&1==1)!=sub),
            f==(((if sub {!a}else{a})&b)|(((if sub {!a}else{a})|b)&z));
    if w==63 {
        assert(((f>>w)&1==1)==(f>>63==1)) by(bit_vector) requires w==63;
    } else {
        assert(((f>>w)&1==1)==((z>>((w+1) as u64))&1==1))
            by(bit_vector) requires w<63,z==f<<1;
    }
}

proof fn residue(g:Goal)
    requires sum(g.op), sum_cell(g,0),
    ensures k0::meaning(g),
{
    let s=choose |s:conversion::Step| #[trigger] conversion::complete(s)
        && s.a==(if g.op==32 {0u64}else{g.x})
        && s.b==(if g.op==32 {g.x}else{g.y})
        && s.sub==(g.op!=22) && s.value==g.out && circuit(s,0);
    reveal(k0::meaning);
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i<t.graph.len(),w<64,3<=id<t.bodies.len()+3,
        sum(g.op),g.op==t.graph@[i as int].op,
    ensures r.is_ok() ==> sum_gates(t,i,w,id as int) && sum_cell(g,w),
))]
fn add(t: Expected, i: usize, g: Goal, w: u64, id: usize) -> Check<()> {
    let (x, y) = if g.op == 32 { (0, g.x) } else { (g.x, g.y) };
    let s = crate::conversion::word(x, y, g.op != 22);
    if s.value != g.out {
        return Err(MATCH);
    }
    sum_wires(t, i, w, id)?;
    #[cfg(verus_keep_ghost)]
    proof! {carry(s,w);assert(sum_cell(g,w));}
    Ok(())
}

#[derive(Clone, Copy)]
struct Counter {
    row: usize,
    base: usize,
    len: usize,
    span: usize,
    node: Node,
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn counted(op:u64)->bool {op==4 || op==6 || op==17}

spec fn length(op:u64)->usize {
    if op==4 {64} else if op==6 {30} else {3}
}

spec fn zeros(t:Expected,i:usize,base:int,j:int)->bool {
    let nz=Signal::Nonzero(i,j as u64);
    let b=table(duplicate(t.graph@[i as int]),(2*j) as u64,(2*j+1) as u64,9);
    &&& gate_at(t,base-60+2*j,nz,b)
    &&& gate_at(t,base-59+2*j,Signal::Zero(i,j as u64),
        prefix(name(nz))+seq![116u8,32u8,102u8,32u8,41u8])
}

spec fn sensor(c:Counter,j:int)->Signal {
    if c.node.op==6 {Signal::Zero(c.row,j as u64)}
    else {Signal::Pin(c.node.x,c.node.refs&1!=0,(if c.node.op==17 {j+3} else {j}) as u64)}
}

spec fn signal(i:usize,v:u64)->Signal {
    if v==0 {Signal::Pin(0,false,0)} else {Signal::Count(i,(v-1) as u64)}
}

spec fn arm(i:usize,v:u64,flip:bool)->Seq<u8> {
    let b=name(signal(i,v));
    if flip {prefix(b)+seq![116u8,32u8,102u8,32u8,41u8]} else {leaf(b)}
}

spec fn transition(t:Expected,c:Counter,j:int,n:int,v:u64,a:u64,b:u64)->bool {
    &&& a<v && b<v
    &&& gate_at(t,c.base+v-1,signal(c.row,v),
        pair(name(sensor(c,j)),arm(c.row,a,false),arm(c.row,b,n+1==c.span)))
}

// v is the one-based gate serial. Zero denotes the constant low.
spec fn tree(t:Expected,c:Counter,j:int,n:int,v:u64)->bool
    decreases c.len-j,
{
    if j>=c.len || n+c.len-j<c.span {v==0}
    else {
        exists |a:u64,b:u64| #[trigger] transition(t,c,j,n,v,a,b)
            && tree(t,c,j+1,n,a)
            && tree(t,c,j+1,if n+1==c.span {0} else {n+1},b)
    }
}

spec fn counter_gates(t:Expected,i:usize,g:Goal,w:u64,id:int)->bool {
    let op=g.op;
    let n=t.graph@[i as int];
    let body=t.bodies@[id-3].0@;
    &&& n.op==op
    &&& if (1u64<<w)>length(op) {body==leaf(pin(0,false,0))}
        else {exists |c:Counter,v:u64| {
            &&& c.node==n && c.row==i && c.len==length(op) && c.span==(1u64<<w)
            &&& c.base+v<=id-w
            &&& op==6 ==> forall |j:int| 0<=j<30 ==> #[trigger] zeros(t,i,c.base as int,j)
            &&& #[trigger] tree(t,c,0,0,v)
            &&& k0::meaning(g) ==> selects(t,c,0,0,v,source(g),set(g.out,w))
            &&& body==leaf(name(signal(i,v)))
        }}
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i<t.graph.len(),base>=60,
    ensures r.is_ok() ==> forall |j:int| 0<=j<30 ==> #[trigger] zeros(t,i,base as int,j),
))]
fn zero_pairs(t: Expected, i: usize, base: usize) -> Check<()> {
    let n = t.graph[i];
    let mut j = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j<=30,base>=60,i<t.graph.len(),n==t.graph@[i as int],
            forall |k:int| 0<=k<j ==> #[trigger] zeros(t,i,base as int,k),
        decreases 30-j,
    ))]
    while j < 30 {
        let id = base - 60 + 2 * j;
        let nz = Signal::Nonzero(i, j as u64);
        let b = definition(t, id, nz)?;
        let w = (2 * j) as u64;
        select(
            b,
            Signal::Pin(n.x, n.refs & 1 != 0, w),
            Signal::Pin(n.x, n.refs & 1 != 0, w + 1),
            9,
        )?;
        invert(definition(t, id + 1, Signal::Zero(i, j as u64))?, nz)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let e=n.refs;
            assert(((if e&1!=0 {3u64}else{0u64})&2!=0)==(e&1!=0)) by(bit_vector);
            assert(((if e&1!=0 {3u64}else{0u64})&1!=0)==(e&1!=0)) by(bit_vector);
            assert(zeros(t,i,base as int,j as int));
        }
        j += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r==signal(i,v),valid(r),
))]
fn counter_signal(i: usize, v: u64) -> Signal {
    if v == 0 {
        Signal::Pin(0, false, 0)
    } else {
        Signal::Count(i, v - 1)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> old(b).0@==arm(i,v,flip)+final(b).0@,
))]
fn counter_arm(b: &mut Cursor, i: usize, v: u64, flip: bool) -> Check<()> {
    start(b, counter_signal(i, v))?;
    if flip {
        eat(b, &[b't', b' ', b'f', b' ', b')'])?;
    } else {
        eat(b, &[b'f', b' ', b't', b' ', b')'])?;
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(b).0@,arm(i,v,flip)+b.0@));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 0<c.span<=64, j<c.len<=64, c.node.op==6 || c.node.op==4 || (c.node.op==17 && c.len==3),
        n<c.span,n<=j,n+c.len-j>=c.span,
        tree(t,c,j+1,n as int,a), tree(t,c,j+1,if n+1==c.span {0} else {n+1},b),
    ensures r.is_ok() ==> tree(t,c,j as int,n as int,v),
))]
fn verify_transition(
    t: Expected,
    c: Counter,
    j: usize,
    n: usize,
    v: u64,
    a: u64,
    b: u64,
) -> Check<()> {
    if v <= a || v <= b || v > usize::MAX as u64 || c.base > usize::MAX - v as usize {
        return Err(MATCH);
    }
    let bit = if c.node.op == 6 {
        Signal::Zero(c.row, j as u64)
    } else {
        Signal::Pin(
            c.node.x,
            c.node.refs & 1 != 0,
            (if c.node.op == 17 { j + 3 } else { j }) as u64,
        )
    };
    let body = definition(t, c.base + v as usize - 1, counter_signal(c.row, v))?;
    let mut p = body;
    start(&mut p, bit)?;
    counter_arm(&mut p, c.row, a, false)?;
    eat(&mut p, &[b' '])?;
    counter_arm(&mut p, c.row, b, n + 1 == c.span)?;
    eat(&mut p, &[b' ', b')'])?;
    if !p.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(body.0@,pair(name(sensor(c,j as int)),arm(c.row,a,false),arm(c.row,b,n+1==c.span))));
        assert(transition(t,c,j as int,n as int,v,a,b));
        assert(tree(t,c,j as int,n as int,v));
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn row(t:Expected,c:Counter,j:int,r:Seq<u64>,end:int)->bool {
    forall |n:int| 0<=n<end && n<=j && n<c.span ==> tree(t,c,j,n,#[trigger] r[n])
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 0<c.span<=64, j<c.len<=64, c.node.op==6 || c.node.op==4 || (c.node.op==17 && c.len==3),
        row(t,c,j+1,next@,c.span as int),
    ensures r.is_ok() ==> row(t,c,j as int,r.unwrap().0@,c.span as int),
))]
fn layer(
    t: Expected,
    c: Counter,
    j: usize,
    next: &[u64; 64],
    first: u64,
) -> Check<([u64; 64], u64)> {
    let mut out = [0u64; 64];
    let mut serial = first;
    let mut n = crate::conversion::first_live(c.span, c.len - j);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall |k:int| 0<=k<n && k<=j && k<c.span implies tree(t,c,j as int,k,#[trigger] out@[k]) by {
            assert(out@[k]==0);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0<c.span<=64, j<c.len<=64, c.node.op==6 || c.node.op==4 || (c.node.op==17 && c.len==3),
            n<=c.span,n+c.len-j>=c.span,row(t,c,j+1,next@,c.span as int),row(t,c,j as int,out@,n as int),
        decreases c.span-n,
    ))]
    while n < c.span && n <= j {
        let (idx, _) = crate::conversion::increment(n, c.span);
        if serial == u64::MAX {
            return Err(MATCH);
        }
        serial += 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(tree(t,c,j+1,n as int,next@[n as int]));
            assert(tree(t,c,j+1,idx as int,next@[idx as int]));
        }
        verify_transition(t, c, j, n, serial, next[n], next[idx])?;
        out[n] = serial;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |k:int| 0<=k<n+1 && k<=j && k<c.span implies tree(t,c,j as int,k,#[trigger] out@[k]) by {
                if k==n {assert(out@[k]==serial);}
            }
        }
        n += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(row(t,c,j as int,out@,c.span as int));}
    Ok((out, serial))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 0<c.span<=64, 0<c.len<=64, c.node.op==6 || c.node.op==4 || (c.node.op==17 && c.len==3),
    ensures r.is_ok() ==> tree(t,c,0,0,r.unwrap()),
))]
fn walk_counter(t: Expected, c: Counter, first: u64) -> Check<u64> {
    let mut next = [0u64; 64];
    let mut j = c.len;
    let mut serial = first;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall |k:int| 0<=k<c.span && k<=j implies tree(t,c,j as int,k,#[trigger] next@[k]) by {
            assert(next@[k]==0);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0<c.span<=64, j<=c.len<=64, c.node.op==6 || c.node.op==4 || (c.node.op==17 && c.len==3),
            row(t,c,j as int,next@,c.span as int),
        decreases j,
    ))]
    while j > 0 {
        j -= 1;
        let (out, last) = layer(t, c, j, &next, serial)?;
        next = out;
        serial = last;
    }
    Ok(next[0])
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires counted(g.op),
    ensures r.is_ok() ==> k0::meaning(g),
))]
fn count_result(g: Goal) -> Check<()> {
    use crate::derivation::occurrences;
    let value = match g.op {
        4 => occurrences(g.x, 2, 64, 1),
        6 => occurrences(g.x, 4, 30, 0),
        _ if g.x < 64 => occurrences(g.x / 8, 2, 3, 1),
        _ => return Err(MATCH),
    };
    if value != g.out {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {reveal(k0::meaning);}
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn segments(len:int,s:int,limit:int)->int
    decreases 2*len-s,
{
    if s<1 || s>len || s>=limit {0}
    else {s*(len+1-s)+segments(len,s*2,limit)}
}
}

// For each residue n < s the live rows range from n through len-s+n.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires len<=64,
    ensures r.0==segments(len as int,1,65),r.1==segments(len as int,1,span as int),
        r.1<=r.0,
))]
fn positions(len: usize, span: usize) -> (usize, u64) {
    let mut s = 1usize;
    let mut total = 0usize;
    let mut first = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1<=s<=128, len<=64, first<=total<=s*4096,
            total+segments(len as int,s as int,65)==segments(len as int,1,65),
            first+segments(len as int,s as int,span as int)==segments(len as int,1,span as int),
        decreases 128-s,
    ))]
    while s <= len {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(0<=s*(len+1-s)<=4096) by(nonlinear_arith) requires 1<=s<=len<=64;
            if s>=span {assert(segments(len as int,s*2,span as int)==0);}
        }
        let size = s * (len + 1 - s);
        if s < span {
            first += size as u64;
        }
        total += size;
        s *= 2;
    }
    (total, first)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i<t.graph.len(),counted(g.op),w<64,3<=id<t.bodies.len()+3,
    ensures r.is_ok() ==> counter_gates(t,i,g,w,id as int) && cell(g,w),
))]
fn counter(t: Expected, i: usize, g: Goal, w: u64, id: usize) -> Check<()> {
    let node = t.graph[i];
    if node.op != g.op {
        return Err(MATCH);
    }
    if w == 0 {
        count_result(g)?;
    }
    let len = match g.op {
        4 => 64,
        6 => 30,
        _ => 3usize,
    };
    let span = 1u64 << w;
    #[cfg(verus_keep_ghost)]
    proof! {assert(span>0) by(bit_vector) requires w<64,span==1u64<<w;}
    let v = if span > len as u64 {
        0
    } else {
        let (total, first) = positions(len, span as usize);
        if id < w as usize || id - (w as usize) < total {
            return Err(MATCH);
        }
        let base = id - w as usize - total;
        if g.op == 6 {
            if base < 60 {
                return Err(MATCH);
            }
            zero_pairs(t, i, base)?;
        }
        let c = Counter {
            row: i,
            base,
            len,
            span: span as usize,
            node,
        };
        let v = walk_counter(t, c, first)?;
        if v > total as u64 {
            return Err(MATCH);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if k0::meaning(g) {counter_root(t,c,v,g,w);}
            assert(exists |d:Counter| d.node==node && d.row==i && d.len==len && d.span==span &&
            d.base+v<=id-w && (g.op==6 ==> forall |j:int| 0<=j<30 ==> #[trigger] zeros(t,i,d.base as int,j))
            && #[trigger] tree(t,d,0,0,v)
            && (k0::meaning(g) ==> selects(t,d,0,0,v,source(g),set(g.out,w))));
        }
        v
    };
    let mut body = t.bodies[id - 3];
    counter_arm(&mut body, i, v, false)?;
    if !body.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(t.bodies@[id-3].0@,leaf(name(signal(i,v)))));
        assert(counter_gates(t,i,g,w,id as int));
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn radix(op:u64)->u64 {if op==6 {4} else {2}}
spec fn wanted(op:u64)->u64 {if op==6 {0} else {1}}
spec fn source(g:Goal)->u64 {if g.op==17 {(g.x/8) as u64} else {g.x}}

// Read the selected arm of the actual transition. Only the crossing arm
// exchanges the two arguments of its successor.
spec fn selects(t:Expected,c:Counter,j:int,n:int,v:u64,x:u64,result:bool)->bool
    decreases c.len-j,
{
    if j>=c.len || n+c.len-j<c.span {v==0 && !result}
    else {
        let d=radix(c.node.op);
        let y=(x/d) as u64;
        exists |a:u64,b:u64| #[trigger] transition(t,c,j,n,v,a,b)
            && if x%d!=wanted(c.node.op) {selects(t,c,j+1,n,a,y,result)}
               else if n+1==c.span {selects(t,c,j+1,0,b,y,!result)}
               else {selects(t,c,j+1,n+1,b,y,result)}
    }
}

proof fn digits_bound(x:u64,d:u64,h:int,target:u64)
    requires h>=0,d>=2,
    ensures 0<=k0::digits(x,d,h,target)<=h,
    decreases h,
{
    if h>0 {digits_bound((x/d) as u64,d,h-1,target);}
}

proof fn counter_digit(t:Expected,c:Counter,j:int,n:int,v:u64,x:u64)
    requires tree(t,c,j,n,v),0<=n<c.span,0<=j<=c.len,
    ensures selects(t,c,j,n,v,x,
        ((n+k0::digits(x,radix(c.node.op),c.len-j,wanted(c.node.op)))/(c.span as int))%2==1),
    decreases c.len-j,
{
    let s=c.span as int;
    let d=radix(c.node.op);
    let target=wanted(c.node.op);
    let k=k0::digits(x,d,c.len-j,target);
    if j==c.len || n+c.len-j<s {
        digits_bound(x,d,c.len-j,target);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(n+k,s,0,n+k);
    } else {
        let (a,b)=choose |a:u64,b:u64| #[trigger] transition(t,c,j,n,v,a,b)
            && tree(t,c,j+1,n,a)
            && tree(t,c,j+1,if n+1==c.span {0} else {n+1},b);
        let y=(x/d) as u64;
        let tail=k0::digits(y,d,c.len-j-1,target);
        if x%d!=target {
            counter_digit(t,c,j+1,n,a,y);
        } else if n+1==s {
            counter_digit(t,c,j+1,0,b,y);
            vstd::arithmetic::div_mod::lemma_div_plus_one(tail,s);
            assert((((n+k)/s)%2==1)!=(tail/s%2==1));
        } else {
            counter_digit(t,c,j+1,n+1,b,y);
        }
        assert(selects(t,c,j,n,v,x,(n+k)/s%2==1));
    }
}

proof fn counter_root(t:Expected,c:Counter,v:u64,g:Goal,w:u64)
    requires tree(t,c,0,0,v),counted(g.op),k0::meaning(g),
        c.node.op==g.op,c.len==length(g.op),w<64,c.span==(1u64<<w),
    ensures selects(t,c,0,0,v,source(g),set(g.out,w)),
{
    reveal(k0::meaning);
    let x=source(g);
    assert(g.out==k0::digits(x,radix(g.op),c.len as int,wanted(g.op)));
    vstd::bits::lemma_u64_pow2_no_overflow(w as nat);
    vstd::bits::lemma_u64_shl_is_mul(1,w);
    vstd::bits::lemma_u64_shr_is_div(g.out,w);
    counter_digit(t,c,0,0,v,x);
    let b=g.out>>w;
    assert(b&1==b%2) by(bit_vector);
}
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn lut_name(kind:u8,d:int)->Seq<u8> {
    let tag=if kind==0 {seq![115u8,117u8,109u8]} else if kind==1 {seq![99u8,97u8,114u8,114u8,121u8]}
        else {seq![98u8,111u8,114u8,114u8,111u8,119u8]};
    tag+seq![(48+d/4) as u8,(48+d/2%2) as u8,(48+d%2) as u8]
}
spec fn lut(kind:u8,d:int)->Seq<u8> {leaf(lut_name(kind,d))}
spec fn two(s:Signal,kind:u8,a:int,b:int)->Seq<u8> {
    pair(name(s),lut(kind,a),lut(kind,b))
}
spec fn four(y:Signal,z:Signal,kind:u8,d:int)->Seq<u8> {
    pair(name(y),two(z,kind,d,d+1),two(z,kind,d+2,d+3))
}
spec fn eight(x:Signal,y:Signal,z:Signal,kind:u8)->Seq<u8> {
    pair(name(x),four(y,z,kind,0),four(y,z,kind,4))
}
spec fn borrow_body(x:Signal,high:bool,z:Signal)->Seq<u8> {
    if high {pair(name(z),two(x,2,2,6),lut(2,7))}
    else {pair(name(z),lut(2,0),two(x,2,1,5))}
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires d<8,
    ensures r.is_ok() ==> old(p).0@==lut(kind,d as int)+final(p).0@,
))]
fn lut_entry(p: &mut Cursor, kind: u8, d: u8) -> Check<()> {
    eat(p, &[b'(', b' '])?;
    read_lut_name(p, kind, d)?;
    eat(p, &[b' ', b'f', b' ', b't', b' ', b')'])?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(p).0@,lut(kind,d as int)+p.0@));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires d<8,
    ensures r.is_ok() ==> old(p).0@==lut_name(kind,d as int)+final(p).0@,
))]
fn read_lut_name(p: &mut Cursor, kind: u8, d: u8) -> Check<()> {
    match kind {
        0 => eat(p, &[b's', b'u', b'm'])?,
        1 => eat(p, &[b'c', b'a', b'r', b'r', b'y'])?,
        _ => eat(p, &[b'b', b'o', b'r', b'r', b'o', b'w'])?,
    }
    eat(p, &[b'0' + d / 4, b'0' + d / 2 % 2, b'0' + d % 2])?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(p).0@,lut_name(kind,d as int)+p.0@));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid(s),a<8,b<8,
    ensures r.is_ok() ==> old(p).0@==two(s,kind,a as int,b as int)+final(p).0@,
))]
fn two_entries(p: &mut Cursor, s: Signal, kind: u8, a: u8, b: u8) -> Check<()> {
    start(p, s)?;
    lut_entry(p, kind, a)?;
    eat(p, &[b' '])?;
    lut_entry(p, kind, b)?;
    eat(p, &[b' ', b')'])?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(p).0@,two(s,kind,a as int,b as int)+p.0@));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid(y),valid(z),d<=4,
    ensures r.is_ok() ==> old(p).0@==four(y,z,kind,d as int)+final(p).0@,
))]
fn four_entries(p: &mut Cursor, y: Signal, z: Signal, kind: u8, d: u8) -> Check<()> {
    start(p, y)?;
    two_entries(p, z, kind, d, d + 1)?;
    eat(p, &[b' '])?;
    two_entries(p, z, kind, d + 2, d + 3)?;
    eat(p, &[b' ', b')'])?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(p).0@,four(y,z,kind,d as int)+p.0@));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid(x),valid(y),valid(z),
    ensures r.is_ok() ==> body.0@==eight(x,y,z,kind),
))]
fn triple(body: Cursor, x: Signal, y: Signal, z: Signal, kind: u8) -> Check<()> {
    let mut p = body;
    start(&mut p, x)?;
    four_entries(&mut p, y, z, kind, 0)?;
    eat(&mut p, &[b' '])?;
    four_entries(&mut p, y, z, kind, 4)?;
    eat(&mut p, &[b' ', b')'])?;
    if !p.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(body.0@,eight(x,y,z,kind)));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid(x),valid(z),
    ensures r.is_ok() ==> body.0@==borrow_body(x,high,z),
))]
fn borrow_gate(body: Cursor, x: Signal, high: bool, z: Signal) -> Check<()> {
    let mut p = body;
    start(&mut p, z)?;
    if high {
        two_entries(&mut p, x, 2, 2, 6)?;
        eat(&mut p, &[b' '])?;
        lut_entry(&mut p, 2, 7)?;
    } else {
        lut_entry(&mut p, 2, 0)?;
        eat(&mut p, &[b' '])?;
        two_entries(&mut p, x, 2, 1, 5)?;
    }
    eat(&mut p, &[b' ', b')'])?;
    if !p.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(body.0@,borrow_body(x,high,z)));}
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn enabled(x:u64,l:u64)->bool {((x>>((10*l) as u64))%1024)!=0}
spec fn previous(i:usize,w:u64,j:u64,tag:u8)->Signal {
    if j==0 {Signal::Pin(0,false,0)} else {Signal::Lane(tag,i,(w-1) as u64)}
}

spec fn lane_bit(t:Expected,i:usize,g:Goal,l:u64,j:u64,first:int,end:int)->bool {
    let w=(10*l+j) as u64;
    let x=Signal::Pin(g.x,false,w);
    let y=Signal::Pin(g.y,false,w);
    let z=Signal::Pin(g.z,false,w);
    let sub=enabled(g.z,l);
    let add=g.op==7 && enabled(g.y,l);
    let diff=if sub {Signal::Lane(100,i,w)}else{x};
    let b=previous(i,w,j,98);
    let c=previous(i,w,j,99);
    let s=if sub && g.op==7 {first+1} else {first};
    let h=if add {s+1} else {s};
    let u=if add && j<8 {h+1} else {h};
    &&& sub && g.op==7 ==> gate_at(t,first,diff,eight(x,z,b,0))
    &&& add ==> gate_at(t,s,Signal::Lane(115,i,w),eight(diff,y,c,0))
    &&& add && j<8 ==> gate_at(t,h,Signal::Lane(99,i,w),eight(diff,y,c,1))
    &&& sub ==> gate_at(t,u,Signal::Lane(98,i,w),borrow_body(x,set(g.z,w),b))
    &&& end==if sub {u+1} else {u}
}

spec fn lane_prefix(t:Expected,i:usize,g:Goal,l:u64,j:u64,first:int,end:int)->bool
    decreases j,
{
    if j==0 {first==end} else {
        exists |k:int| #[trigger] lane_bit(t,i,g,l,(j-1) as u64,k,end)
            && lane_prefix(t,i,g,l,(j-1) as u64,first,k)
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires l<6,j<9,
    ensures r.is_ok() ==> at<=r.unwrap() && lane_bit(t,i,g,l,j,at as int,r.unwrap() as int),
))]
fn channel_bit(t: Expected, i: usize, g: Goal, l: u64, j: u64, at: usize) -> Check<usize> {
    if at > usize::MAX - 4 {
        return Err(MATCH);
    }
    let w = 10 * l + j;
    let x = Signal::Pin(g.x, false, w);
    let y = Signal::Pin(g.y, false, w);
    let z = Signal::Pin(g.z, false, w);
    let sub = (g.z >> (10 * l)) % 1024 != 0;
    let add = g.op == 7 && (g.y >> (10 * l)) % 1024 != 0;
    let diff = if sub { Signal::Lane(b'd', i, w) } else { x };
    let low = Signal::Pin(0, false, 0);
    let b = if j == 0 {
        low
    } else {
        Signal::Lane(b'b', i, w - 1)
    };
    let c = if j == 0 {
        low
    } else {
        Signal::Lane(b'c', i, w - 1)
    };
    let mut k = at;
    if sub && g.op == 7 {
        triple(definition(t, k, diff)?, x, z, b, 0)?;
        k += 1;
    }
    if add {
        triple(definition(t, k, Signal::Lane(b's', i, w))?, diff, y, c, 0)?;
        k += 1;
        if j < 8 {
            triple(definition(t, k, Signal::Lane(b'c', i, w))?, diff, y, c, 1)?;
            k += 1;
        }
    }
    if sub {
        borrow_gate(
            definition(t, k, Signal::Lane(b'b', i, w))?,
            x,
            g.z >> w & 1 == 1,
            b,
        )?;
        k += 1;
    }
    Ok(k)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires l<6,
    ensures r.is_ok() ==> first<=r.unwrap() && lane_prefix(t,i,g,l,9,first as int,r.unwrap() as int),
))]
fn channel_bits(t: Expected, i: usize, g: Goal, l: u64, first: usize) -> Check<usize> {
    let mut j = 0u64;
    let mut at = first;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant l<6,j<=9,first<=at,lane_prefix(t,i,g,l,j,first as int,at as int),
        decreases 9-j,
    ))]
    while j < 9 {
        let end = channel_bit(t, i, g, l, j, at)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            append_bit(t,i,g,l,j,first as int,at as int,end as int);
        }
        at = end;
        j += 1;
    }
    Ok(at)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn union_body(x:Signal,y:Signal)->Seq<u8> {
    pair(name(x),half(name(y),9),half(name(y),11))
}

spec fn group(t:Expected,i:usize,g:Goal,l:u64,prior:Signal,next:Signal,first:int,end:int)->bool {
    if enabled(g.z,l) {
        let b=Signal::Lane(98,i,(10*l+8) as u64);
        &&& lane_prefix(t,i,g,l,9,first,end-1)
        &&& next==Signal::Lane(109,i,l)
        &&& gate_at(t,end-1,next,union_body(prior,b))
    } else {
        next==prior && lane_prefix(t,i,g,l,9,first,end)
    }
}

spec fn groups(t:Expected,i:usize,g:Goal,l:u64,miss:Signal,first:int,end:int)->bool
    decreases l,
{
    if l==0 {miss==Signal::Pin(0,false,0) && end==first && first>=3}
    else {
        exists |p:Signal,k:int| #[trigger] group(t,i,g,(l-1) as u64,p,miss,k,end)
            && groups(t,i,g,(l-1) as u64,p,first,k)
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r<=216,
))]
fn channel_size(g: Goal) -> usize {
    let mut size = 0usize;
    let mut l = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant l<=6,size<=36*l,
        decreases 6-l,
    ))]
    while l < 6 {
        if (g.z >> (10 * l)) % 1024 != 0 {
            size += if g.op == 7 { 19 } else { 10 };
        }
        if g.op == 7 && (g.y >> (10 * l)) % 1024 != 0 {
            size += 17;
        }
        l += 1;
    }
    size
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> valid(r.unwrap().0) &&
        groups(t,i,g,6,r.unwrap().0,r.unwrap().1 as int,end as int),
))]
fn channel_gates(t: Expected, i: usize, g: Goal, end: usize) -> Check<(Signal, usize)> {
    let size = channel_size(g);
    if end < size + 3 {
        return Err(MATCH);
    }
    let (miss, at) = channel_block(t, i, g, end - size)?;
    if at != end {
        return Err(MATCH);
    }
    Ok((miss, end - size))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first>=3,
    ensures r.is_ok() ==> valid(r.unwrap().0) && first<=r.unwrap().1 &&
        groups(t,i,g,6,r.unwrap().0,first as int,r.unwrap().1 as int),
))]
fn channel_block(t: Expected, i: usize, g: Goal, first: usize) -> Check<(Signal, usize)> {
    let mut at = first;
    let mut miss = Signal::Pin(0, false, 0);
    let mut l = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant l<=6,valid(miss),first<=at,groups(t,i,g,l,miss,first as int,at as int),
        decreases 6-l,
    ))]
    while l < 6 {
        let k = channel_bits(t, i, g, l, at)?;
        let (next, after) = if (g.z >> (10 * l)) % 1024 != 0 {
            if k == usize::MAX {
                return Err(MATCH);
            }
            let b = Signal::Lane(b'b', i, 10 * l + 8);
            let m = Signal::Lane(b'm', i, l);
            select(definition(t, k, m)?, miss, b, 9)?;
            (m, k + 1)
        } else {
            (miss, k)
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(group(t,i,g,l,miss,next,at as int,after as int));
            append_group(t,i,g,l,miss,next,first as int,at as int,after as int);
        }
        at = after;
        miss = next;
        l += 1;
    }
    Ok((miss, at))
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn route(g:Goal,i:usize,miss:Signal,w:u64)->Seq<u8> {
    let x=Signal::Pin(g.x,false,w);
    let l=w/10;
    let add=enabled(g.y,l);
    if g.op==8 {
        if w==0 {prefix(name(miss))+seq![116u8,32u8,102u8,32u8,41u8]}
        else {leaf(pin(0,false,0))}
    } else if w<60 && w%10<9 && (add || enabled(g.z,l)) {
        let value=Signal::Lane(if add {115u8}else{100u8},i,w);
        pair(name(miss),leaf(name(value)),leaf(name(x)))
    } else {leaf(name(x))}
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires w<64,valid(miss),
    ensures r.is_ok() ==> body.0@==route(g,i,miss,w),
))]
fn channel_route(body: Cursor, g: Goal, i: usize, miss: Signal, w: u64) -> Check<()> {
    let mut p = body;
    let x = Signal::Pin(g.x, false, w);
    if g.op == 8 {
        if w == 0 {
            return invert(body, miss);
        }
        operand(&mut p, 0, false, 0)?;
        eat(&mut p, &[b'f', b' ', b't', b' ', b')'])?;
    } else {
        let k = 10 * (w / 10);
        let add = (g.y >> k) % 1024 != 0;
        if w < 60 && w % 10 < 9 && (add || (g.z >> k) % 1024 != 0) {
            let value = Signal::Lane(if add { b's' } else { b'd' }, i, w);
            start(&mut p, miss)?;
            start(&mut p, value)?;
            eat(&mut p, &[b'f', b' ', b't', b' ', b')', b' '])?;
            start(&mut p, x)?;
            eat(&mut p, &[b'f', b' ', b't', b' ', b')', b' ', b')'])?;
        } else {
            start(&mut p, x)?;
            eat(&mut p, &[b'f', b' ', b't', b' ', b')'])?;
        }
    }
    if !p.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(body.0@,route(g,i,miss,w)));}
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn outputs(t:Expected,i:usize,g:Goal,a:Seq<App>,root:int,base:usize,miss:Signal,n:int)->bool {
    &&& witness::board(a,root)
    &&& forall |w:int| 0<=w<n ==> ({
        let j=#[trigger] a[root].args@[w];
        let id=base+w;
        &&& j<root && a[j as int].id==id
        &&& 3<=id<t.names@.len() && id-3<t.bodies@.len()
        &&& witness::wire(t.names@[id].0@,i as u64,w as u64)
        &&& t.bodies@[id-3].0@==route(g,i,miss,w as u64)
        &&& witness::options(a,j as int,2,((g.out>>(w as u64))&1) as int)
    })
}

pub(crate) closed spec fn channel_result(t:Expected,i:usize,a:Seq<App>,root:int)->bool {
    let g=t.goals@[i as int];
    &&& i<t.goals@.len() && (g.op==7 || g.op==8)
    &&& exists |a:LaneTables| #[trigger] bound_tables(t,a)
    &&& k0::lanes(g)
    &&& exists |base:usize,miss:Signal| (exists |first:int| #[trigger] groups(t,i,g,6,miss,first,base as int))
        && #[trigger] outputs(t,i,g,a,root,base,miss,64)
}

pub(crate) proof fn channel_meaning(t:Expected,i:usize,a:Seq<App>,root:int)
    requires channel_result(t,i,a,root),
    ensures k0::meaning(t.goals@[i as int]),
{reveal(k0::meaning);}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i<t.goals.len(),t.goals@[i as int].op==7 || t.goals@[i as int].op==8,
    ensures r.is_ok() ==> channel_result(t,i,a@,root as int),
))]
pub(crate) fn channels(t: Expected, i: usize, a: &[App], root: usize) -> Check<()> {
    let g = t.goals[i];
    let tables = read_tables(t)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        table_contract(t,tables);
        assert(exists |q:LaneTables| #[trigger] bound_tables(t,q));
    }
    table_lanes(&tables, g)?;
    if root >= a.len() || a[root].id != 2 || a[root].args.len() != 64 {
        return Err(MATCH);
    }
    let first = a[root].args[0];
    if first >= root {
        return Err(MATCH);
    }
    let base = a[first].id;
    if base < 3 || base > usize::MAX - 64 {
        return Err(MATCH);
    }
    let (miss, _) = channel_gates(t, i, g, base)?;
    let mut w = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant w<=64,3<=base<=usize::MAX-64,valid(miss),
            outputs(t,i,g,a@,root as int,base,miss,w as int),
        decreases 64-w,
    ))]
    while w < 64 {
        let id = base + w as usize;
        let j = a[root].args[w as usize];
        if j >= root || a[j].id != id || id >= t.names.len() || id - 3 >= t.bodies.len() {
            return Err(MATCH);
        }
        wire_name(t.names[id], i as u64, w)?;
        channel_route(t.bodies[id - 3], g, i, miss, w)?;
        let value = g.out;
        let v = (value >> w) & 1;
        #[cfg(verus_keep_ghost)]
        proof! {assert(v<=1) by(bit_vector) requires v==value>>w&1;}
        choices(a, j, 2, v as usize)?;
        #[cfg(verus_keep_ghost)]
        proof! {assert(outputs(t,i,g,a@,root as int,base,miss,w+1));}
        w += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(channel_result(t,i,a@,root as int));}
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn append_bit(t:Expected,i:usize,g:Goal,l:u64,j:u64,first:int,k:int,end:int)
    requires j<9,lane_prefix(t,i,g,l,j,first,k),lane_bit(t,i,g,l,j,k,end),
    ensures lane_prefix(t,i,g,l,(j+1) as u64,first,end),
{
    let m=(j+1) as u64;
    assert((m-1) as u64==j);
    assert(exists |q:int| #[trigger] lane_bit(t,i,g,l,(m-1) as u64,q,end)
        && lane_prefix(t,i,g,l,(m-1) as u64,first,q));
    reveal_with_fuel(lane_prefix,2);
}
proof fn append_group(t:Expected,i:usize,g:Goal,l:u64,p:Signal,next:Signal,first:int,q:int,end:int)
    requires l<6,groups(t,i,g,l,p,first,q),group(t,i,g,l,p,next,q,end),
    ensures groups(t,i,g,(l+1) as u64,next,first,end),
{
    let m=(l+1) as u64;
    assert((m-1) as u64==l);
    assert(exists |old:Signal,k:int| #[trigger] group(t,i,g,(m-1) as u64,old,next,k,end)
        && groups(t,i,g,(m-1) as u64,old,first,k));
    reveal_with_fuel(groups,2);
}
}

// Work out which literal pairs must publish wires before reading the suffix.
#[cfg(verus_keep_ghost)]
verus! {
spec fn uses(n:Node,j:int)->bool {
    (n.refs&1!=0 && n.x==j) || (n.refs&2!=0 && n.y==j) || (n.refs&4!=0 && n.z==j)
}

spec fn used(p:Seq<Node>,n:int,j:int)->bool {
    exists |k:int| 0<=k<n && uses(#[trigger] p[k],j)
}

spec fn direct(p:Seq<Node>,i:int)->bool {
    let n=p[i];
    &&& n.refs==0 && n.z==0 && (n.op==21 || 25<=n.op<=27)
    &&& !used(p,p.len() as int,i)
}

proof fn extend_usage(p:Seq<Node>,i:usize,j:int)
    requires i<p.len(),
    ensures used(p,i+1,j)==(used(p,i as int,j) || uses(p[i as int],j)),
{
    if used(p,i+1,j) {
        let k=choose |k:int| 0<=k<i+1 && uses(#[trigger] p[k],j);
        if k<i {assert(used(p,i as int,j));}
    }
    if used(p,i as int,j) {
        let k=choose |k:int| 0<=k<i && uses(#[trigger] p[k],j);
        assert(used(p,i+1,j));
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i<=4096,
    ensures r.is_ok() ==> forall |j:int| 0<=j<4096 ==>
        #[trigger] final(a)@[j]==(old(a)@[j] || (edge && slot==j)),
))]
fn mark(a: &mut [bool; 4096], i: usize, slot: u64, edge: bool) -> Check<()> {
    if edge {
        if slot >= i as u64 {
            return Err(MATCH);
        }
        a[slot as usize] = true;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires p.len()<=4096,
    ensures r.is_ok() ==> forall |j:int| 0<=j<4096 ==>
        #[trigger] r.unwrap()@[j]==used(p@,p.len() as int,j),
))]
fn references(p: &[Node]) -> Check<[bool; 4096]> {
    let mut a = [false; 4096];
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=p.len()<=4096,
            forall |j:int| 0<=j<4096 ==> #[trigger] a@[j]==used(p@,i as int,j),
        decreases p.len()-i,
    ))]
    while i < p.len() {
        let n = p[i];
        mark(&mut a, i, n.x, n.refs & 1 != 0)?;
        mark(&mut a, i, n.y, n.refs & 2 != 0)?;
        mark(&mut a, i, n.z, n.refs & 4 != 0)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |j:int| 0<=j<4096 implies #[trigger] a@[j]==used(p@,i+1,j)
                by {extend_usage(p@,i,j);}
        }
        i += 1;
    }
    Ok(a)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn count_block(t:Expected,i:usize,op:u64,at:int,base:int)->bool {
    &&& op==6 ==> forall |j:int| 0<=j<30 ==> #[trigger] zeros(t,i,at,j)
    &&& base==at+segments(length(op) as int,1,65)
    &&& forall |j:int| at<=j<base ==>
        (#[trigger] t.names@[j]).0@==name(Signal::Count(i,(j-at) as u64))
}

spec fn helpers(t:Expected,i:usize,g:Goal,first:int,base:int)->bool {
    if counted(g.op) {
        count_block(t,i,g.op,first+(if g.op==6 {60int} else {0int}),base)
    } else if g.op==7 || g.op==8 {
        exists |m:Signal| #[trigger] groups(t,i,g,6,m,first,base)
    } else {first==base}
}

// Sums place the parity and carry immediately before their output.
// The last column drops the carry. Subtraction also inverts one input.
spec fn offset(op:u64,w:int)->int {
    if sum(op) {w*(if op==22 {3int} else {4int})-(if w==64 {1int} else {0int})}
    else {w}
}

spec fn output_gate(t:Expected,i:usize,base:int,w:int)->bool {
    let op=t.graph@[i as int].op;
    let id=base+offset(op,w+1)-1;
    &&& 3<=id<t.names@.len() && id-3<t.bodies@.len()
    &&& witness::wire(t.names@[id].0@,i as u64,w as u64)
    &&& sum(op) ==> sum_gates(t,i,w as u64,id)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i<t.graph.len(),first>=129,
    ensures r.is_ok() ==> first<=r.unwrap() && helpers(t,i,g,first as int,r.unwrap() as int),
))]
fn helper_end(t: Expected, i: usize, g: Goal, first: usize) -> Check<usize> {
    let len = match g.op {
        7 | 8 => {
            let (_miss, end) = channel_block(t, i, g, first)?;
            #[cfg(verus_keep_ghost)]
            proof! {assert(groups(t,i,g,6,_miss,first as int,end as int));}
            return Ok(end);
        }
        4 => 64,
        6 => 30,
        17 => 3usize,
        _ => return Ok(first),
    };
    if first > usize::MAX - 60 {
        return Err(MATCH);
    }
    let at = if g.op == 6 {
        zero_pairs(t, i, first + 60)?;
        first + 60
    } else {
        first
    };
    let (total, _) = positions(len, 1);
    if at > t.names.len() || total > t.names.len() - at {
        return Err(MATCH);
    }
    let mut id = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant at<=id<=at+total<=t.names.len(),
            forall |j:int| at<=j<id ==>
                (#[trigger] t.names@[j]).0@==name(Signal::Count(i,(j-at) as u64)),
        decreases at+total-id,
    ))]
    while id < at + total {
        definition(t, id, Signal::Count(i, (id - at) as u64))?;
        id += 1;
    }
    Ok(id)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i<t.graph.len(),base>=129,
    ensures r.is_ok() ==> base<=r.unwrap() &&
        r.unwrap()==base+offset(t.graph@[i as int].op,64) &&
        forall |w:int| 0<=w<64 ==> #[trigger] output_gate(t,i,base as int,w),
))]
fn output_end(t: Expected, i: usize, base: usize) -> Check<usize> {
    let op = t.graph[i].op;
    let mut at = base;
    let mut w = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant w<=64,129<=base<=at,at==base+offset(op,w as int),
            i<t.graph.len(),op==t.graph@[i as int].op,
            forall |k:int| 0<=k<w ==> #[trigger] output_gate(t,i,base as int,k),
        decreases 64-w,
    ))]
    while w < 64 {
        if at > usize::MAX - 4 {
            return Err(MATCH);
        }
        let count = match op {
            22 => {
                if w == 63 {
                    2
                } else {
                    3
                }
            }
            24 | 32 => {
                if w == 63 {
                    3
                } else {
                    4
                }
            }
            _ => 1usize,
        };
        at += count;
        let id = at - 1;
        if id >= t.names.len() || id - 3 >= t.bodies.len() {
            return Err(MATCH);
        }
        wire_name(t.names[id], i as u64, w)?;
        if matches!(op, 22 | 24 | 32) {
            sum_wires(t, i, w, id)?;
        }
        #[cfg(verus_keep_ghost)]
        proof! {assert(output_gate(t,i,base as int,w as int));}
        w += 1;
    }
    Ok(at)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn application(i:usize,g:Goal,d:bool,w:u64)->Seq<u8> {
    let id=base(g.op)+2*((g.x>>w)&1)+((g.y>>w)&1);
    let x=if d {label(id)} else {pin(i as u64,true,w)};
    seq![32u8]+prefix(x)+(if set(g.out,w) {seq![98u8,97u8,100u8,32u8,111u8,107u8]}
        else {seq![111u8,107u8,32u8,98u8,97u8,100u8]})+seq![32u8,41u8]
}

spec fn result_text(i:usize,g:Goal,d:bool,w:int)->Seq<u8>
    decreases w,
{
    if w<=0 {seq![40u8,32u8,98u8,111u8,97u8,114u8,100u8]}
    else {result_text(i,g,d,w-1)+application(i,g,d,(w-1) as u64)}
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires w<64, d ==> g.op==21 || 25<=g.op<=27,
    ensures r.is_ok() ==> old(b).0@==application(i,g,d,w)+final(b).0@,
))]
fn result_column(b: &mut Cursor, i: usize, g: Goal, d: bool, w: u64) -> Check<()> {
    eat(b, &[b' '])?;
    if d {
        let k = truth(g, w)?;
        let x = g.x;
        let y = g.y;
        #[cfg(verus_keep_ghost)]
        proof! {assert(x>>w&1<=1 && y>>w&1<=1) by(bit_vector);}
        gate(b, k + 2 * ((x >> w) & 1) as u8 + ((y >> w) & 1) as u8)?;
    } else {
        operand(b, i as u64, true, w)?;
    }
    if g.out >> w & 1 == 1 {
        eat(b, &[b'b', b'a', b'd', b' ', b'o', b'k'])?;
    } else {
        eat(b, &[b'o', b'k', b' ', b'b', b'a', b'd'])?;
    }
    eat(b, &[b' ', b')'])?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(b).0@,application(i,g,d,w)+b.0@));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires d ==> g.op==21 || 25<=g.op<=27,
    ensures r.is_ok() ==> row.0@==result_text(i,g,d,64)+seq![32u8,41u8],
))]
fn result_row(row: Cursor, i: usize, g: Goal, d: bool) -> Check<()> {
    let mut b = row;
    eat(&mut b, &[b'(', b' ', b'b', b'o', b'a', b'r', b'd'])?;
    let mut w = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant w<=64,row.0@==result_text(i,g,d,w as int)+b.0@,
            d ==> g.op==21 || 25<=g.op<=27,
        decreases 64-w,
    ))]
    while w < 64 {
        result_column(&mut b, i, g, d, w)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(result_text(i,g,d,w+1)==result_text(i,g,d,w as int)+application(i,g,d,w));
            assert(ext_equal(row.0@,result_text(i,g,d,w+1)+b.0@));
        }
        w += 1;
    }
    eat(&mut b, &[b' ', b')'])?;
    if !b.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(row.0@,result_text(i,g,d,64)+seq![32u8,41u8]));}
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn segment(t:Expected,i:usize,first:int,end:int)->bool {
    let g=t.goals@[i as int];
    let d=direct(t.graph@,i as int);
    &&& g.op==t.graph@[i as int].op
    &&& t.rows@[t.aux@.len()+i].0@==result_text(i,g,d,64)+seq![32u8,41u8]
    &&& if d {first==end} else {
        exists |base:int| #[trigger] helpers(t,i,g,first,base)
            && first<=base && end==base+offset(g.op,64)
            && forall |w:int| 0<=w<64 ==> #[trigger] output_gate(t,i,base,w)
    }
}

spec fn emitted(t:Expected,i:int,at:int)->bool
    decreases t.graph@.len()-i,
{
    if i>=t.graph@.len() {at==t.names@.len()} else {
        exists |end:int| #[trigger] segment(t,i as usize,at,end) && emitted(t,i+1,end)
    }
}

pub closed spec fn generated(t:Expected)->bool {
    &&& t.graph@.len()==t.goals@.len()<=4096
    &&& t.rows@.len()==t.aux@.len()+t.graph@.len()
    &&& emitted(t,0,129)
}

pub(crate) proof fn counts(t:Expected)
    requires generated(t),
    ensures t.graph@.len()==t.goals@.len()<=4096,
        t.rows@.len()==t.aux@.len()+t.graph@.len(),
{}

proof fn advance(t:Expected,i:usize,at:usize,end:usize)
    requires i<t.graph@.len(),segment(t,i,at as int,end as int),
    ensures emitted(t,i+1,end as int) ==> emitted(t,i as int,at as int),
{
    reveal_with_fuel(emitted,2);
    if emitted(t,i+1,end as int) {
        assert(segment(t,(i as int) as usize,at as int,end as int));
        assert(exists |e:int| #[trigger] segment(t,i,at as int,e) && emitted(t,i+1,e));
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i<t.graph.len()==t.goals.len(),t.rows.len()==t.aux.len()+t.graph.len(),
        first>=129,referenced==used(t.graph@,t.graph@.len() as int,i as int),
    ensures r.is_ok() ==> first<=r.unwrap() && segment(t,i,first as int,r.unwrap() as int),
))]
fn check_segment(t: Expected, i: usize, first: usize, referenced: bool) -> Check<usize> {
    let n = t.graph[i];
    let g = t.goals[i];
    if n.op != g.op {
        return Err(MATCH);
    }
    let d = !referenced && n.refs == 0 && n.z == 0 && matches!(n.op, 21 | 25..=27);
    result_row(t.rows[t.aux.len() + i], i, g, d)?;
    if d {
        return Ok(first);
    }
    let base = helper_end(t, i, g, first)?;
    let end = output_end(t, i, base)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(helpers(t,i,g,first as int,base as int));
        assert(segment(t,i,first as int,end as int));
    }
    Ok(end)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires t.rows.len()==t.aux.len()+t.graph.len(),
    ensures r.is_ok() ==> generated(t),
))]
pub(crate) fn check_generated(t: Expected) -> Check<()> {
    if t.graph.len() != t.goals.len() || t.graph.len() > 4096 {
        return Err(MATCH);
    }
    let used_rows = references(t.graph)?;
    let mut i = 0usize;
    let mut at = 129usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=t.graph.len()==t.goals.len()<=4096,at>=129,
            t.rows.len()==t.aux.len()+t.graph.len(),
            forall |j:int| 0<=j<4096 ==> #[trigger] used_rows@[j]==used(t.graph@,t.graph@.len() as int,j),
            emitted(t,i as int,at as int) ==> generated(t),
        decreases t.graph.len()-i,
    ))]
    while i < t.graph.len() {
        let end = check_segment(t, i, at, used_rows[i])?;
        #[cfg(verus_keep_ghost)]
        proof! {advance(t,i,at,end);}
        at = end;
        i += 1;
    }
    if at != t.names.len() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(emitted(t,i as int,at as int));}
    Ok(())
}

// Entries 0..4 select union. The next three blocks of eight are the
// sum, borrow and carry rows in selectors.mm0, in declaration order.
type LaneTables = [bool; 28];

#[cfg(verus_keep_ghost)]
verus! {
spec fn table_value(k:int)->bool {
    1<=k<=3 || k==5 || k==6 || k==8 || k==11
        || 13<=k<=15 || k==19 || k==23 || 25<=k<=27
}

spec fn table_name(k:int)->Seq<u8> {
    if k<4 {label(9+k)} else {
        lut_name(if k<12 {0u8} else if k<20 {2u8} else {1u8},(k-4)%8)
    }
}

spec fn table_entry(t:Expected,k:int,value:bool)->bool {
    let id=if k<4 {9+k} else {85+k};
    &&& value==table_value(k)
    &&& id<t.names@.len() && id-3<t.bodies@.len()
    &&& t.names@[id].0@==table_name(k)
    &&& t.bodies@[id-3].0@==leaf(pin(if value {1} else {0},false,0))
}

spec fn constants(t:Expected)->bool {
    &&& t.names@.len()>=5 && t.bodies@.len()>=2
    &&& t.names@[3].0@==pin(0,false,0) && t.names@[4].0@==pin(1,false,0)
    &&& t.bodies@[0].0@==seq![102u8] && t.bodies@[1].0@==seq![116u8]
}

spec fn bound_tables(t:Expected,a:LaneTables)->bool {
    constants(t) && forall |k:int| 0<=k<28 ==> table_entry(t,k,#[trigger] a@[k])
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> constants(t),
))]
fn check_constants(t: Expected) -> Check<()> {
    if t.names.len() < 5 || t.bodies.len() < 2 {
        return Err(MATCH);
    }
    let mut low = t.names[3];
    let mut high = t.names[4];
    let mut f = t.bodies[0];
    let mut yes = t.bodies[1];
    eat(&mut low, &[b'l', b'o', b'w'])?;
    eat(&mut high, &[b'h', b'i', b'g', b'h'])?;
    eat(&mut f, &[b'f'])?;
    eat(&mut yes, &[b't'])?;
    if !low.0.is_empty() || !high.0.is_empty() || !f.0.is_empty() || !yes.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(0u64>>0&1==0 && 1u64>>0&1!=0) by(bit_vector);
        assert(ext_equal(t.names@[3].0@,pin(0,false,0)));
        assert(ext_equal(t.names@[4].0@,pin(1,false,0)));
        assert(ext_equal(t.bodies@[0].0@,seq![102u8]));
        assert(ext_equal(t.bodies@[1].0@,seq![116u8]));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires k<28,
    ensures r.is_ok() ==> table_entry(t,k as int,r.unwrap()),
))]
fn read_entry(t: Expected, k: usize) -> Check<bool> {
    let id = if k < 4 { 9 + k } else { 85 + k };
    if id >= t.names.len() || id - 3 >= t.bodies.len() {
        return Err(MATCH);
    }
    let mut tag = t.names[id];
    if k < 4 {
        eat(&mut tag, &[b'u', b'n', b'i', b'o', b'n'])?;
        eat(&mut tag, &[b'0' + (k / 2) as u8, b'0' + (k % 2) as u8])?;
    } else {
        read_lut_name(
            &mut tag,
            if k < 12 {
                0
            } else if k < 20 {
                2
            } else {
                1
            },
            ((k - 4) % 8) as u8,
        )?;
    }
    let mut body = t.bodies[id - 3];
    if !tag.0.is_empty() || body.0.len() < 3 {
        return Err(MATCH);
    }
    let value = body.0[2] == b'h';
    operand(&mut body, value as u64, false, 0)?;
    eat(&mut body, &[b'f', b' ', b't', b' ', b')'])?;
    if !body.0.is_empty() || value != matches!(k,1..=3|5|6|8|11|13..=15|19|23|25..=27) {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(t.names@[id as int].0@,table_name(k as int)));
        assert(ext_equal(t.bodies@[id-3].0@,leaf(pin(value as u64,false,0))));
    }
    Ok(value)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> bound_tables(t,r.unwrap()),
))]
fn read_tables(t: Expected) -> Check<LaneTables> {
    check_constants(t)?;
    let mut tables = [false; 28];
    let mut j = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j<=28,forall |k:int| 0<=k<j ==> table_entry(t,k,#[trigger] tables@[k]),
        decreases 28-j,
    ))]
    while j < 28 {
        tables[j] = read_entry(t, j)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |k:int| 0<=k<j+1 implies table_entry(t,k,#[trigger] tables@[k]) by {}
        }
        j += 1;
    }
    Ok(tables)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn verified_luts(a:LaneTables)->bool {
    forall |k:int| 0<=k<28 ==> #[trigger] a@[k]==table_value(k)
}

proof fn table_contract(t:Expected,a:LaneTables)
    requires bound_tables(t,a),
    ensures verified_luts(a),
{
    assert forall |k:int| 0<=k<28 implies #[trigger] a@[k]==table_value(k) by {
        assert(table_entry(t,k,a@[k]));
    }
}

spec fn index(x:bool,y:bool,z:bool)->int {4*(x as int)+2*(y as int)+(z as int)}

proof fn entry_rule(a:LaneTables,x:bool,y:bool,z:bool)
    requires verified_luts(a),
    ensures
        (x as int)+(y as int)+(z as int)==(a@[4+index(x,y,z)] as int)+2*(a@[20+index(x,y,z)] as int),
        (x as int)-(y as int)-(z as int)==(a@[4+index(x,y,z)] as int)-2*(a@[12+index(x,y,z)] as int),
        a@[12+index(x,y,z)]==if y==z {y} else {!x},
        a@[2*(x as int)+(y as int)]==(x||y),
{
    let j=index(x,y,z);
    assert(0<=j<8);
    assert(a@[4+j]==table_value(4+j));
    assert(a@[12+j]==table_value(12+j));
    assert(a@[20+j]==table_value(20+j));
    assert(a@[2*(x as int)+(y as int)]==table_value(2*(x as int)+(y as int)));
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires verified_luts(*a),
    ensures sub ==> (x as int)-(y as int)-(z as int)==(r.0 as int)-2*(r.1 as int),
        !sub ==> (x as int)+(y as int)+(z as int)==(r.0 as int)+2*(r.1 as int),
        r.0==a@[4+index(x,y,z)],
        r.1==a@[(if sub {12int} else {20int})+index(x,y,z)],
))]
fn lookup(a: &LaneTables, x: bool, y: bool, z: bool, sub: bool) -> (bool, bool) {
    let j = 4 * (x as usize) + 2 * (y as usize) + (z as usize);
    #[cfg(verus_keep_ghost)]
    proof! {entry_rule(*a,x,y,z);}
    let flag = if sub {
        // The MM0 borrow gate only branches on x when y and z differ.
        let k = if y {
            if z {
                7
            } else if x {
                6
            } else {
                2
            }
        } else if !z {
            0
        } else if x {
            5
        } else {
            1
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(a@[12+k]==table_value(12+k));
            assert(a@[12+k]==a@[12+index(x,y,z)]);
        }
        a[12 + k]
    } else {
        a[20 + j]
    };
    (a[4 + j], flag)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn capacity(bits:u64)->int
    decreases bits,
{
    if bits==0 {1} else {2*capacity((bits-1) as u64)}
}

proof fn capacity_range(bits:u64)
    requires bits<=9,
    ensures 1<=capacity(bits)<=512,
{
    assert(capacity(9)==512) by(compute_only);
    reveal_with_fuel(capacity,10);
}
}

// The outgoing carry of the ninth column is only a domain guard.
// The output word contains the nine sum bits and no carry bit.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires verified_luts(*a),bits<=9,
        x<capacity(bits),y<capacity(bits),z<capacity(bits),
    ensures r.0<capacity(bits),
        r.1==(x<z+(b as int)),
        x-z-(b as int)+y+(c as int)==r.0+(if r.2 {capacity(bits)}else{0})-(if r.1 {capacity(bits)}else{0}),
    decreases bits,
))]
fn ripple(
    a: &LaneTables,
    x: u64,
    y: u64,
    z: u64,
    b: bool,
    c: bool,
    bits: u64,
) -> (u64, bool, bool) {
    if bits == 0 {
        return (0, b, c);
    }
    let (d, next_b) = lookup(a, x % 2 == 1, z % 2 == 1, b, true);
    let (v, next_c) = lookup(a, d, y % 2 == 1, c, false);
    let (high, borrow, carry) = ripple(a, x / 2, y / 2, z / 2, next_b, next_c, bits - 1);
    #[cfg(verus_keep_ghost)]
    proof! {
        capacity_range(bits);
        assert(capacity(bits)==2*capacity((bits-1) as u64));
        assert(x%2==(if d {1int}else{0})+z%2+(b as int)-2*(next_b as int));
        assert((d as int)+y%2+(c as int)==(v as int)+2*(next_c as int));
        assert(borrow==(x<z+(b as int)));
    }
    (high * 2 + v as u64, borrow, carry)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires verified_luts(*a),g.op==7 || g.op==8,
    ensures r.is_ok() ==> k0::lanes(g),
))]
fn table_lanes(a: &LaneTables, g: Goal) -> Check<()> {
    #[cfg(verus_keep_ghost)]
    proof! {assert(capacity(9)==512) by(compute_only);}
    if g.y >> 60 != 0 || g.z >> 60 != 0 {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let y=g.y;
        let z=g.z;
        assert(y<0x1000000000000000 && z<0x1000000000000000) by(bit_vector)
            requires y>>60==0,z>>60==0;
    }
    let mut miss = false;
    let mut fits = true;
    let mut same = g.out >> 60 == g.x >> 60;
    let mut lane = 0u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant lane<=6, verified_luts(*a),capacity(9)==512,
            forall |l:u32| l<lane ==> #[trigger] k0::legal(g,l),
            miss==(exists |l:u32| l<lane && #[trigger] k0::lacks(g,l)),
            !miss ==> fits==(forall |l:u32| l<lane ==> #[trigger] k0::next_digit(g,l)<=511),
            !miss && fits ==> same==(g.out>>60==g.x>>60 &&
                forall |l:u32| l<lane ==> #[trigger] k0::updated(g,l)),
        decreases 6-lane,
    ))]
    while lane < 6 {
        let w = 10 * lane;
        let x = (g.x >> w) % 1024;
        let y = (g.y >> w) % 1024;
        let z = (g.z >> w) % 1024;
        if x >= 512 || y >= 512 || z >= 512 {
            return Err(MATCH);
        }
        let (v, b, c) = ripple(a, x, y, z, false, false, 9);
        #[cfg(verus_keep_ghost)]
        proof! {
            entry_rule(*a,miss,b,false);
            assert(k0::legal(g,lane));
            assert(b==k0::lacks(g,lane));
            assert(!b ==> (c==(k0::next_digit(g,lane)>511)));
            assert(!b && !c ==> (k0::updated(g,lane)==((g.out>>w)%1024==v)));
        }
        miss = a[2 * (miss as usize) + (b as usize)];
        fits = fits && !c;
        same = same && (g.out >> w) % 1024 == v;
        lane += 1;
    }
    if !miss && !fits {
        return Err(MATCH);
    }
    let ok = if g.op == 8 {
        g.out == (!miss) as u64
    } else if miss {
        g.out == g.x
    } else {
        same
    };
    if !ok {
        return Err(MATCH);
    }
    Ok(())
}
