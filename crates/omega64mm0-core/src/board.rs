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
    mapped(op) || sum(op) || op==3 || op==15 || op==19 || op==21 || 25<=op<=29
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
    requires named(s),
    ensures r.is_ok() ==> old(b).0@==name(s)+final(b).0@,
))]
fn identifier(b: &mut Cursor, s: Signal) -> Check<()> {
    let (row, w) = match s {
        Signal::Inverse(i, w) => {
            eat(b, &[b'i', b'n', b'v'])?;
            (i, w)
        }
        Signal::Parity(i, w) => {
            eat(b, &[b'p', b'a', b'r'])?;
            (i, w)
        }
        Signal::Carry(i, w) => {
            eat(b, &[b'c', b'a', b'r', b'r', b'y'])?;
            (i, w)
        }
        Signal::Pin(_, _, _) => return Err(MATCH),
    };
    number(b, row as u64)?;
    eat(b, &[b'w'])?;
    number(b, w)?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(b).0@,name(s)+b.0@));}
    Ok(())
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
