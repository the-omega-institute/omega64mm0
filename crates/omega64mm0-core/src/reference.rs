//! Check one reference proof against the fixed arithmetic definitions.
//! This is a version check. No per-request verifier calls it.
#[cfg(verus_keep_ghost)]
use crate::columns::{combined_text, flag_wire, sum_wire, table_sources, table_text};
use crate::reader::Cursor;
use crate::text::{eat, Expected};
use crate::unify::CAP;
use crate::Check;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

const MISMATCH: &str = "ARITHMETIC_TABLE_MISMATCH";

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn operation_name(k:int,sub:bool)->Seq<u8> {
    let family=if sub {seq![115u8,117u8,98u8]} else {seq![97u8,100u8,100u8]};
    family+seq![(48+k/4) as u8,(48+(k/2)%2) as u8,(48+k%2) as u8]
}

pub open spec fn logic_name(id:int)->Seq<u8> {
    let prefix=if id<9 {seq![109u8,101u8,101u8,116u8]}
        else if id<13 {seq![117u8,110u8,105u8,111u8,110u8]} else {seq![120u8,111u8,114u8]};
    let k=(id-5)%4;
    prefix+seq![(48+k/2) as u8,(48+k%2) as u8]
}

pub open spec fn logic_wire(id:int)->int {
    let k=(id-5)%4;
    if id<9 {(k==3) as int} else if id<13 {(k!=0) as int} else {(k==1 || k==2) as int}
}

pub open spec fn logic_row(t:Expected,id:int)->bool {
    &&& t.names@[id].0@==logic_name(id)
    &&& t.bodies@[id-3].0@==table_text(t,logic_wire(id))
}

pub open spec fn spelling(t:Expected)->bool {
    &&& t.bodies@.len()>=126
    &&& forall |id:int| 5<=id<17 ==> #[trigger] logic_row(t,id)
    &&& t.names@.len()>=129
    &&& forall |i:int| 0<=i<8 ==> ({
        &&& (#[trigger] t.names@[113+i]).0@==operation_name(i,false)
        &&& t.names@[121+i].0@==operation_name(i,true)
    })
}

pub open spec fn established(g:Seq<u8>)->bool {
    &&& g==crate::GENESIS@
    &&& exists |t:Expected| crate::text::canonical_text(t) && #[trigger] table_sources(t) && spelling(t)
}

pub proof fn selected_name(t:Expected,k:int,sub:bool)
    requires established(crate::GENESIS@),crate::text::canonical_text(t),0<=k<8,
    ensures t.names@.len()>=129,
        t.names@[crate::columns::pair_id(k,sub)].0@==operation_name(k,sub),
{
    let u=choose |u:Expected| crate::text::canonical_text(u) && #[trigger] table_sources(u) && spelling(u);
    crate::text::same_genesis(t,u);
    assert(u.names@[113+k].0@==operation_name(k,false));
    assert(u.names@[121+k].0@==operation_name(k,true));
}

pub proof fn selected_logic(t:Expected,id:int)
    requires established(crate::GENESIS@),crate::text::canonical_text(t),5<=id<17,
    ensures logic_row(t,id),
{
    let u=choose |u:Expected| crate::text::canonical_text(u) && #[trigger] table_sources(u) && spelling(u);
    crate::text::same_genesis(t,u);
    assert(logic_row(u,id));
    assert(t.names@[id].0@==u.names@[id].0@);
    assert(t.bodies@[id-3].0@==u.bodies@[id-3].0@);
    assert(t.names@[3].0@==u.names@[3].0@ && t.names@[4].0@==u.names@[4].0@);
}

spec fn row(t:Expected,k:int)->bool {
    &&& t.names@[113+k].0@==operation_name(k,false)
    &&& t.names@[121+k].0@==operation_name(k,true)
    &&& t.bodies@[86+k].0@==table_text(t,sum_wire(k))
    &&& t.bodies@[94+k].0@==table_text(t,flag_wire(k,true))
    &&& t.bodies@[102+k].0@==table_text(t,flag_wire(k,false))
    &&& t.bodies@[110+k].0@==combined_text(t,89+k,105+k)
    &&& t.bodies@[118+k].0@==combined_text(t,89+k,97+k)
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(r =>
    requires t.names.len()>=129,v<=1,
    ensures r.is_ok() ==> b.0@==table_text(t,v as int),
))]
fn selector(t: Expected, b: Cursor, v: usize) -> Check<()> {
    let mut p = b;
    eat(&mut p, &[b'(', b' '])?;
    eat(&mut p, t.names[3 + v].0)?;
    eat(&mut p, &[b' ', b'f', b' ', b't', b' ', b')'])?;
    if !p.0.is_empty() {
        return Err(MISMATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(b.0@,table_text(t,v as int)));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(r =>
    requires t.names.len()>=129,89<=s<97,97<=f<113,
    ensures r.is_ok() ==> b.0@==combined_text(t,s as int,f as int),
))]
fn pair(t: Expected, b: Cursor, s: usize, f: usize) -> Check<()> {
    let mut p = b;
    let flag = t.names[f].0;
    eat(&mut p, &[b'(', b' '])?;
    eat(&mut p, t.names[s].0)?;
    eat(&mut p, &[b' ', b'(', b' '])?;
    eat(&mut p, flag)?;
    eat(
        &mut p,
        &[
            b' ', b'b', b'0', b' ', b'b', b'1', b' ', b')', b' ', b'(', b' ',
        ],
    )?;
    eat(&mut p, flag)?;
    eat(
        &mut p,
        &[b' ', b'b', b'2', b' ', b'b', b'3', b' ', b')', b' ', b')'],
    )?;
    if !p.0.is_empty() {
        return Err(MISMATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(b.0@,combined_text(t,s as int,f as int)));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(r =>
    requires t.names.len()>=129,t.bodies.len()>=126,
    ensures r.is_ok() ==> forall |id:int| 5<=id<17 ==> #[trigger] logic_row(t,id),
))]
fn logic_tables(t: Expected) -> Check<()> {
    let mut id = 5;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant 5<=id<=17,t.names.len()>=129,t.bodies.len()>=126,
            forall |j:int| 5<=j<id ==> #[trigger] logic_row(t,j),
        decreases 17-id,
    ))]
    while id < 17 {
        let k = (id - 5) % 4;
        let x = b'0' + (k / 2) as u8;
        let y = b'0' + (k % 2) as u8;
        let name = t.names[id].0;
        let v = if id < 9 {
            if !crate::same(name, &[b'm', b'e', b'e', b't', x, y]) {
                return Err(MISMATCH);
            }
            (k == 3) as usize
        } else if id < 13 {
            if !crate::same(name, &[b'u', b'n', b'i', b'o', b'n', x, y]) {
                return Err(MISMATCH);
            }
            (k != 0) as usize
        } else {
            if !crate::same(name, &[b'x', b'o', b'r', x, y]) {
                return Err(MISMATCH);
            }
            (k == 1 || k == 2) as usize
        };
        selector(t, t.bodies[id - 3], v)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(name@,logic_name(id as int)));
            assert(logic_row(t,id as int));
        }
        id += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(r =>
    ensures r.is_ok() ==> table_sources(t) && spelling(t),
))]
fn tables(t: Expected) -> Check<()> {
    if t.names.len() < 129
        || t.bodies.len() < 126
        || !crate::same(t.bodies[0].0, &[b'f'])
        || !crate::same(t.bodies[1].0, &[b't'])
    {
        return Err(MISMATCH);
    }
    logic_tables(t)?;
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant k<=8,t.names.len()>=129,t.bodies.len()>=126,
            forall |j:int| 0<=j<k ==> #[trigger] row(t,j),
        decreases 8-k,
    ))]
    while k < 8 {
        let x = b'0' + (k / 4) as u8;
        let y = b'0' + ((k / 2) % 2) as u8;
        let i = b'0' + (k % 2) as u8;
        if !crate::same(t.names[113 + k].0, &[b'a', b'd', b'd', x, y, i])
            || !crate::same(t.names[121 + k].0, &[b's', b'u', b'b', x, y, i])
        {
            return Err(MISMATCH);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(t.names@[113+k].0@,operation_name(k as int,false)));
            assert(ext_equal(t.names@[121+k].0@,operation_name(k as int,true)));
        }
        let sum = if k == 1 || k == 2 || k == 4 || k == 7 {
            1
        } else {
            0
        };
        let borrow = if k == 1 || k == 2 || k == 3 || k == 7 {
            1
        } else {
            0
        };
        let carry = if k == 3 || k == 5 || k == 6 || k == 7 {
            1
        } else {
            0
        };
        selector(t, t.bodies[86 + k], sum)?;
        selector(t, t.bodies[94 + k], borrow)?;
        selector(t, t.bodies[102 + k], carry)?;
        pair(t, t.bodies[110 + k], 89 + k, 105 + k)?;
        pair(t, t.bodies[118 + k], 89 + k, 97 + k)?;
        #[cfg(verus_keep_ghost)]
        proof! {assert(row(t,k as int));}
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall |i:int| 0<=i<8 implies ({
            &&& (#[trigger] t.names@[113+i]).0@==operation_name(i,false)
            &&& t.names@[121+i].0@==operation_name(i,true)
        }) by {assert(row(t,i));}
        assert(ext_equal(t.bodies@[0].0@,seq![102u8]));
        assert(ext_equal(t.bodies@[1].0@,seq![116u8]));
        assert forall |i:int| 0<=i<8 implies ({
            &&& (#[trigger] t.bodies@[86+i]).0@==table_text(t,sum_wire(i))
            &&& t.bodies@[94+i].0@==table_text(t,flag_wire(i,true))
            &&& t.bodies@[102+i].0@==table_text(t,flag_wire(i,false))
            &&& t.bodies@[110+i].0@==combined_text(t,89+i,105+i)
            &&& t.bodies@[118+i].0@==combined_text(t,89+i,97+i)
        }) by {assert(row(t,i));}
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(r =>
    ensures r.is_ok() ==> established(crate::GENESIS@) && table_sources(t) && crate::text::canonical_text(t),
))]
pub fn check(t: Expected, proof: &[u8]) -> Check<()> {
    if tables(t).is_err() {
        return Err(MISMATCH);
    }
    let mut work = alloc::vec![0usize; CAP];
    crate::file::verify(proof, t, &mut work)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::file::accepted_source(proof@,t);
        crate::text::checked_layout(t);
        assert(exists |u:Expected| crate::text::canonical_text(u) && #[trigger] table_sources(u) && spelling(u));
    }
    Ok(())
}
