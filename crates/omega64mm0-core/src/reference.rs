//! Bind a reference proof to the fixed definitions. A receiver can perform
//! this check on its own layout. It verifies the entire source and proof,
//! including the strict label policy, without re-parsing the target.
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
pub open spec fn sum_name(k:int)->Seq<u8> {
    seq![115u8,117u8,109u8]+seq![(48+k/4) as u8,(48+(k/2)%2) as u8,(48+k%2) as u8]
}

pub open spec fn borrow_name(k:int)->Seq<u8> {
    seq![98u8,111u8,114u8,114u8,111u8,119u8]
        +seq![(48+k/4) as u8,(48+(k/2)%2) as u8,(48+k%2) as u8]
}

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

pub open spec fn reverse_id(id:int)->int {
    if id<21 {id-4} else {id-16}
}

pub open spec fn reverse_row(t:Expected,id:int)->bool {
    let k=(id-17)%4;
    let family=if id<21 {b"same"@} else {b"noPair"@};
    &&& t.names@[id].0@==family+seq![(48+k/2) as u8,(48+k%2) as u8]
    &&& t.bodies@[id-3].0@==crate::columns::call_text(t,reverse_id(id),seq![116u8,32u8,102u8,32u8,41u8])
}

pub open spec fn transpose_index(j:int)->int {
    8*(j%8)+j/8
}

pub open spec fn transpose_row(t:Expected,j:int)->bool {
    let digits=if j<10 {seq![(48+j) as u8]} else {seq![(48+j/10) as u8,(48+j%10) as u8]};
    &&& t.names@[25+j].0@==b"transpose"@+digits
    &&& t.bodies@[22+j].0@==crate::text::spelling(transpose_index(j) as usize,64)
}

pub open spec fn routing(t:Expected)->bool {
    &&& forall |id:int| 17<=id<25 ==> #[trigger] reverse_row(t,id)
    &&& forall |j:int| 0<=j<64 ==> #[trigger] transpose_row(t,j)
}

pub proof fn selected_routing(t:Expected)
    requires established(crate::GENESIS@),crate::text::canonical_text(t),
    ensures routing(t),t.names@.len()>=129,t.bodies@.len()>=126,
{
    let u=choose |u:Expected| crate::text::canonical_text(u) && #[trigger] table_sources(u) && spelling(u);
    crate::text::same_genesis(t,u);
    assert forall |id:int| 17<=id<25 implies #[trigger] reverse_row(t,id) by {
        assert(reverse_row(u,id));
        assert(t.names@[reverse_id(id)].0@==u.names@[reverse_id(id)].0@);
    }
    assert forall |j:int| 0<=j<64 implies #[trigger] transpose_row(t,j) by {
        assert(transpose_row(u,j));
    }
}

pub open spec fn spelling(t:Expected)->bool {
    &&& routing(t)
    &&& t.bodies@.len()>=126
    &&& forall |id:int| 5<=id<17 ==> #[trigger] logic_row(t,id)
    &&& t.names@.len()>=129
    &&& forall |i:int| 0<=i<8 ==> ({
        &&& (#[trigger] t.names@[89+i]).0@==sum_name(i)
        &&& t.names@[97+i].0@==borrow_name(i)
    })
    &&& forall |i:int| 0<=i<8 ==> ({
        &&& (#[trigger] t.names@[113+i]).0@==operation_name(i,false)
        &&& t.names@[121+i].0@==operation_name(i,true)
    })
}

pub open spec fn established(g:Seq<u8>)->bool {
    &&& g==crate::GENESIS@
    &&& exists |t:Expected| crate::text::canonical_text(t) && #[trigger] table_sources(t) && spelling(t)
}

pub proof fn selected_sum(t:Expected,k:int)
    requires established(crate::GENESIS@),crate::text::canonical_text(t),0<=k<8,
    ensures t.names@.len()>=129,t.names@[89+k].0@==sum_name(k),
{
    let u=choose |u:Expected| crate::text::canonical_text(u) && #[trigger] table_sources(u) && spelling(u);
    crate::text::same_genesis(t,u);
    assert(u.names@[89+k].0@==sum_name(k));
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
    &&& t.names@[89+k].0@==sum_name(k)
    &&& t.names@[97+k].0@==borrow_name(k)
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
    requires t.names.len()>=129,t.bodies.len()>=126,
    ensures r.is_ok() ==> routing(t),
))]
fn routing_tables(t: Expected) -> Check<()> {
    let mut id = 17;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant 17<=id<=25,t.names.len()>=129,t.bodies.len()>=126,
            forall |i:int| 17<=i<id ==> #[trigger] reverse_row(t,i),
        decreases 25-id,
    ))]
    while id < 25 {
        let mut name = t.names[id];
        let op = if id < 21 {
            eat(&mut name, b"same")?;
            id - 4
        } else {
            eat(&mut name, b"noPair")?;
            id - 16
        };
        let k = (id - 17) % 4;
        if !crate::same(name.0, &[b'0' + (k / 2) as u8, b'0' + (k % 2) as u8]) {
            return Err(MISMATCH);
        }
        let mut body = t.bodies[id - 3];
        eat(&mut body, &[b'(', b' '])?;
        eat(&mut body, t.names[op].0)?;
        eat(&mut body, &[b' '])?;
        if !crate::same(body.0, &[b't', b' ', b'f', b' ', b')']) {
            return Err(MISMATCH);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(t.bodies@[id-3].0@,crate::columns::call_text(t,op as int,seq![116u8,32u8,102u8,32u8,41u8])));
            assert(reverse_row(t,id as int));
        }
        id += 1;
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant 0<=j<=64,t.names.len()>=129,t.bodies.len()>=126,
            forall |i:int| 0<=i<j ==> #[trigger] transpose_row(t,i),
        decreases 64-j,
    ))]
    while j < 64 {
        let mut name = t.names[25 + j];
        eat(&mut name, b"transpose")?;
        if j < 10 {
            eat(&mut name, &[b'0' + j as u8])?;
        } else {
            eat(&mut name, &[b'0' + (j / 10) as u8, b'0' + (j % 10) as u8])?;
        }
        let mut body = t.bodies[22 + j];
        crate::text::variable(&mut body, 8 * (j % 8) + j / 8, 64)?;
        if !name.0.is_empty() || !body.0.is_empty() {
            return Err(MISMATCH);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let digits=if j<10 {seq![(48+j) as u8]} else {seq![(48+j/10) as u8,(48+j%10) as u8]};
            assert(ext_equal(t.names@[25+j].0@,b"transpose"@+digits));
            assert(ext_equal(t.bodies@[22+j].0@,crate::text::spelling(transpose_index(j as int) as usize,64)));
            assert(transpose_row(t,j as int));
        }
        j += 1;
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
    // The table reader runs before check_source. A referenced name must
    // already fit in the fixed prefix, even for externally supplied views.
    let mut id = 3usize;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant 3<=id<=129<=t.names.len(),
            forall |j:int| 3<=j<id ==> (#[trigger] t.names@[j]).0@.len()<=crate::GENESIS@.len(),
        decreases 129-id,
    ))]
    while id < 129 {
        if t.names[id].0.len() > crate::GENESIS.len() {
            return Err(MISMATCH);
        }
        id += 1;
    }
    logic_tables(t)?;
    routing_tables(t)?;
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
        if !crate::same(t.names[89 + k].0, &[b's', b'u', b'm', x, y, i])
            || !crate::same(t.names[97 + k].0, &[b'b', b'o', b'r', b'r', b'o', b'w', x, y, i])
            || !crate::same(t.names[113 + k].0, &[b'a', b'd', b'd', x, y, i])
            || !crate::same(t.names[121 + k].0, &[b's', b'u', b'b', x, y, i])
        {
            return Err(MISMATCH);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(t.names@[89+k].0@,sum_name(k as int)));
            assert(ext_equal(t.names@[97+k].0@,borrow_name(k as int)));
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
            &&& (#[trigger] t.names@[89+i]).0@==sum_name(i)
            &&& t.names@[97+i].0@==borrow_name(i)
        }) by {assert(row(t,i));}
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

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn verified_prefix(t:Expected,m:Seq<u8>)->bool {
    &&& crate::file::accepted(m,t)
    &&& exists |d:Seq<crate::conversion::Definition>| #[trigger] crate::columns::fixed_library(t,d)
}
}

// file::verify binds these labels to the exact theorem lines. Preserve
// the strict reader's pending stem even across unrelated theorem names.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> crate::pairing(labels@)==Some(None),
))]
fn check_labels(labels: &[Cursor]) -> Check<()> {
    let mut pending = None;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {reveal_with_fuel(crate::pairing,2);}
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=labels.len(),
            crate::pairing(labels@.take(i as int))==Some(crate::stem(pending)),
        decreases labels.len()-i,
    ))]
    while i < labels.len() {
        pending = crate::next_label(pending, labels[i].0)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let prefix=labels@.take(i+1);
            assert(ext_equal(prefix.take(i as int),labels@.take(i as int)));
            assert(crate::pairing(prefix)==Some(crate::stem(pending)));
        }
        i += 1;
    }
    if pending.is_some() {
        return Err("MISSING_WITNESS_PROOF");
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(labels@.take(i as int),labels@));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(r =>
    ensures r.is_ok() ==> established(crate::GENESIS@) && table_sources(t) && crate::text::canonical_text(t)
        && crate::file::isolated(proof@)
        && verified_prefix(t,proof@) && crate::checked(t.source.0@,proof@,t.rows.len())
        && crate::pairing(t.labels@)==Some(None)
        && t.source.0.len()<=16777216 && 48<=proof.len()<=33554432,
))]
pub fn check(t: Expected, proof: &[u8]) -> Check<()> {
    if t.source.0.len() > crate::TARGET_LIMIT || proof.len() > crate::PROOF_LIMIT {
        return Err(crate::unify::LIMIT);
    }
    if tables(t).is_err() {
        return Err(MISMATCH);
    }
    let mut work = alloc::vec![0usize; CAP];
    crate::file::verify(proof, t, &mut work)?;
    check_labels(t.labels)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(crate::checked(t.source.0@,proof@,t.rows.len()));
        crate::file::accepted_source(proof@,t);
        crate::text::checked_layout(t);
        assert(exists |u:Expected| crate::text::canonical_text(u) && #[trigger] table_sources(u) && spelling(u));
        crate::file::inspect_expansion(t);
        let d=choose |d:Seq<crate::conversion::Definition>| #[trigger] crate::file::complete_library(t,d);
        crate::columns::fixed_definitions(t,proof@,d);
        assert(crate::columns::fixed_library(t,d));
    }
    Ok(())
}
