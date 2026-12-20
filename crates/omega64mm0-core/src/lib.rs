//! Omega64 MM0 profile. The caller supplies bytes and has no proof authority.
#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
extern crate alloc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
pub mod columns;
pub mod conversion;
pub mod file;
pub mod machine;
pub mod reader;
pub mod reference;
pub mod text;
pub mod unify;
use reader::Cursor;
use text::Expected;
pub use text::GENESIS;
use unify::{CAP, LIMIT, MATCH};

type Check<T> = Result<T, &'static str>;

pub const WITNESS: [u8; 8] = [b'_', b'w', b'i', b't', b'n', b'e', b's', b's'];
pub const SOUND: [u8; 6] = [b'_', b's', b'o', b'u', b'n', b'd'];
const TARGET_LIMIT: usize = 16777216;
const PROOF_LIMIT: usize = 33554432;

// The views below are candidates. check_source reconstructs all bytes, including
// delimiters, declarations, signatures and each occurrence of the premise.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_err() ==> forall |j:int| 0<=j<old(src).0.len() ==> old(src).0@[j]!=delimiter,
        r.is_ok() ==> {
            let n=r.unwrap()@.len() as int;
            &&& final(src).0.len()+n+1==old(src).0.len()
            &&& r.unwrap()@==old(src).0@.take(n)
            &&& old(src).0@[n]==delimiter
            &&& final(src).0@==old(src).0@.skip(n+1)
            &&& forall |j:int| 0<=j<n ==> old(src).0@[j]!=delimiter
        },
))]
fn until<'a>(src: &mut Cursor<'a>, delimiter: u8) -> Check<&'a [u8]> {
    let mut i = 0;
    let b = src.0;
    // Skip only groups without a match. Scan the first matching group in order.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=b.len(), forall |j:int| 0<=j<i ==> b@[j]!=delimiter,
        decreases b.len()-i,
    ))]
    while b.len() - i >= 8 {
        if (b[i] == delimiter)
            | (b[i + 1] == delimiter)
            | (b[i + 2] == delimiter)
            | (b[i + 3] == delimiter)
            | (b[i + 4] == delimiter)
            | (b[i + 5] == delimiter)
            | (b[i + 6] == delimiter)
            | (b[i + 7] == delimiter)
        {
            break;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |j:int| 0<=j<i+8 implies b@[j]!=delimiter by {
                if j>=i {
                    assert(j==i || j==i+1 || j==i+2 || j==i+3
                        || j==i+4 || j==i+5 || j==i+6 || j==i+7);
                }
            }
        }
        i += 8;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=b.len(), forall |j:int| 0<=j<i ==> b@[j]!=delimiter,
        decreases b.len()-i,
    ))]
    while i < b.len() && b[i] != delimiter {
        i += 1;
    }
    let part = src.take(i)?;
    src.take(1)?;
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(src.0@, b@.skip(i+1))); }
    Ok(part)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> 3<=r.unwrap().len()<=16777216
        && final(line).0.len()+r.unwrap().len()+2<=old(line).0.len(),
))]
fn formula_bytes<'a>(line: &mut Cursor<'a>) -> Check<&'a [u8]> {
    until(line, b'$')?;
    let expr = until(line, b'$')?;
    if expr.len() < 3 || expr.len() > 16777216 {
        return Err(MATCH);
    }
    Ok(expr)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> r.unwrap().len()>0 && final(line).0.len()+5<=old(line).0.len()
        && final(line).0.len()+r.unwrap().len()<=old(line).0.len(),
))]
fn formula(line: &mut Cursor) -> Check<Vec<u8>> {
    let expr = formula_bytes(line)?;
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1<=i<expr.len(),decreases expr.len()-i,
    ))]
    while i < expr.len() - 1 && expr[i] != b' ' {
        i += 1;
    }
    let atom = i == expr.len() - 1;
    #[cfg(verus_keep_ghost)]
    proof! {assert(expr.len()+2+line.0.len()<=old(line).0.len());}
    let mut data = Vec::with_capacity(if atom { expr.len() - 2 } else { expr.len() + 2 });
    if !atom {
        data.push(b'(');
        data.push(b' ');
    }
    let (_, tail) = expr.split_at(1);
    let (inner, _) = tail.split_at(tail.len() - 1);
    data.extend_from_slice(inner);
    if !atom {
        data.push(b' ');
        data.push(b')');
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(data.len()+line.0.len()<=old(line).0.len());}
    Ok(data)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.len()==buffers.len(),
))]
fn views(buffers: &[Vec<u8>]) -> Vec<Cursor<'_>> {
    let mut result = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=buffers.len(),result.len()==i, decreases buffers.len()-i,
    ))]
    while i < buffers.len() {
        result.push(Cursor(buffers[i].as_slice()));
        i += 1;
    }
    result
}

#[cfg(verus_keep_ghost)]
verus! {
// Logical payload bytes only. The allocator may reserve additional capacity.
spec fn stored(xs:Seq<Vec<u8>>)->nat
    decreases xs.len(),
{
    if xs.len()==0 {0} else {stored(xs.drop_last())+xs.last()@.len()}
}

proof fn stored_push(xs:Seq<Vec<u8>>,x:Vec<u8>)
    ensures stored(xs.push(x))==stored(xs)+x.len(),
{
    assert(ext_equal(xs.push(x).drop_last(),xs));
}

// On a 64-bit layout count one 24-byte buffer header per body or
// conclusion and 16 bytes for each name, label and borrowed formula.
spec fn parsed_bytes(d:nat,h:nat,p:int)->int {
    p+56*(d+h)+48
}

proof fn parse_space(d:nat,h:nat,p:int)
    requires p+6*d+10*h<=TARGET_LIMIT,11*d+20*h<=TARGET_LIMIT,
    // Even an interrupted line can add a name and a buffer before views exist.
    ensures parsed_bytes(d,h,p)+40+8*CAP<=95134506,
        d+h+3<=798908 ==> parsed_bytes(d,h,p)<=56722514,
{
    unify::slot_limit();
    assert(d+h<=1525201);
}

proof fn strict_space(d:nat,h:nat,p:int,n:nat)
    requires n==d+h+3,p+6*d+10*h<=TARGET_LIMIT,11*d+20*h<=TARGET_LIMIT,
    ensures parsed_bytes(d,h,p)+8*CAP<=95134506,
        n<=798908 ==> parsed_bytes(d,h,p)+file::scratch(n as int)<=220602322,
{
    parse_space(d,h,p);
    if n<=798908 {file::scratch_limit(n as int);}
}

pub open spec fn suffix(name:Seq<u8>,ending:Seq<u8>)->Option<Seq<u8>> {
    let n=name.len()-ending.len();
    if n>=0 && name.skip(n)==ending {Some(name.take(n))} else {None}
}

// The outer option rejects an invalid prefix. The inner option holds a pending stem.
pub open spec fn pairing(names:Seq<Cursor>)->Option<Option<Seq<u8>>>
    decreases names.len(),
{
    let k=names.len() as int;
    if k<=0 {Some(None)} else {
        let last=names[k-1].0@;
        let prev=pairing(names.take(k-1));
        let w=suffix(last,WITNESS@);
        let s=suffix(last,SOUND@);
        if prev.is_none(){None}
        else if w.is_some(){
            if prev.unwrap().is_none() && w.unwrap().len()>0 {Some(w)} else {None}
        }else if s.is_some(){
            if prev.unwrap()==s {Some(None)} else {None}
        }else{prev}
    }
}
pub open spec fn stem(p:Option<&[u8]>)->Option<Seq<u8>>{
    if p.is_some(){Some(p.unwrap()@)}else{None}
}

pub open spec fn checked(target:Seq<u8>,mmb:Seq<u8>,n:usize)->bool{
    exists |t:Expected| t.source.0@==target && t.rows@.len()==n
        && #[trigger] file::accepted(mmb,t) && file::expanded(t)
        && pairing(t.labels@)==Some(None)
        && text::fixed(t) && text::unique_names(t.names@) && text::unique_names(t.labels@)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(labels)@.len()==old(labels)@.len()+1,
        final(labels)@.take(old(labels)@.len() as int)==old(labels)@,
        final(labels)@[old(labels)@.len() as int].0@==name@,
))]
fn push_label<'a>(labels: &mut Vec<Cursor<'a>>, name: &'a [u8]) {
    labels.push(Cursor(name));
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(labels@.take(old(labels)@.len() as int),old(labels)@));}
}

/// Check the fixed MM0 prefix and every MM0B conversion. The returned count
/// is the number of conditional theorems, not the number of program rows.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> genesis@==GENESIS@ && checked(target@,mmb@,r.unwrap())
        && file::isolated(mmb@)
        && r.unwrap()>0 && target.len()<=16777216 && 48<=mmb.len()<=33554432
        && 126+r.unwrap()<=file::proof_commands(mmb@)
        && file::proof_commands(mmb@)+2*126+65*r.unwrap()<=64*mmb.len()
        && 3*126 + 66*r.unwrap() <= 64*mmb.len(),
))]
pub fn verify_strict(genesis: &[u8], target: &[u8], mmb: &[u8]) -> Check<usize> {
    if genesis.len() != GENESIS.len() || genesis != GENESIS.as_slice() {
        return Err("GENESIS_MISMATCH");
    }
    if target.len() > TARGET_LIMIT || mmb.len() > PROOF_LIMIT {
        return Err(LIMIT);
    }
    let mut prefix = Cursor(target);
    text::eat(&mut prefix, GENESIS)?;
    let mut src = Cursor(target);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0<=i<=5,src.0.len()+i<=target.len(),decreases 5-i,
    ))]
    while i < 5 {
        until(&mut src, b'\n')?;
        i += 1;
    }
    let mut names = Vec::new();
    names.push(Cursor(b"ok"));
    names.push(Cursor(b"bad"));
    names.push(Cursor(b"board"));
    let mut labels = Vec::new();
    let mut definitions = Vec::new();
    let mut conclusions = Vec::new();
    let mut premise = Vec::new();
    let mut pending: Option<&[u8]> = None;
    #[cfg(verus_keep_ghost)]
    proof! {reveal_with_fuel(pairing,2);}
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant pairing(labels@)==Some(stem(pending)),target.len()<=TARGET_LIMIT,
            names.len()==definitions.len()+3, labels.len()==conclusions.len(),
            stored(definitions@)+stored(conclusions@)+premise.len()
                +6*definitions.len()+10*conclusions.len()+src.0.len()<=target.len(),
            11*definitions.len()+20*conclusions.len()+src.0.len()<=target.len(),
        decreases src.0.len(),
    ))]
    while !src.0.is_empty() {
        #[cfg(verus_keep_ghost)]
        proof! {
            parse_space(definitions@.len(),conclusions@.len(),
                stored(definitions@)+stored(conclusions@)+premise.len()+src.0.len());
        }
        let mut line = Cursor(until(&mut src, b'\n')?);
        let kind = until(&mut line, b' ')?;
        if kind == b"def".as_slice() && labels.is_empty() {
            names.push(Cursor(until(&mut line, b' ')?));
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(stored(definitions@)+stored(conclusions@)+premise.len()
                    +line.0.len()+src.0.len()+6*(definitions.len()+1)<=target.len());
                assert(stored(definitions@)+stored(conclusions@)+premise.len()+line.0.len()
                    +16*(names.len()+labels.len())+24*(definitions.len()+conclusions.len())<=95134506);
            }
            let body = formula(&mut line)?;
            #[cfg(verus_keep_ghost)]
            proof! {stored_push(definitions@,body);}
            definitions.push(body);
        } else if kind == b"theorem".as_slice() {
            let name = until(&mut line, b':')?;
            pending = next_label(pending, name)?;
            push_label(&mut labels, name);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(pairing(labels@)==Some(stem(pending)));
                assert(stored(definitions@)+stored(conclusions@)+premise.len()
                    +line.0.len()+src.0.len()+6*definitions.len()+10*labels.len()<=target.len());
            }
            if conclusions.is_empty() {
                premise = formula(&mut line)?;
            } else {
                // check_content compares every occurrence with the first premise.
                formula_bytes(&mut line)?;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(stored(definitions@)+stored(conclusions@)+premise.len()+line.0.len()
                    +16*(names.len()+labels.len())+24*(definitions.len()+conclusions.len())<=95134506);
            }
            let result = formula(&mut line)?;
            #[cfg(verus_keep_ghost)]
            proof! {stored_push(conclusions@,result);}
            conclusions.push(result);
        } else {
            return Err(MATCH);
        }
    }
    if pending.is_some() {
        return Err("MISSING_WITNESS_PROOF");
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        parse_space(definitions@.len(),conclusions@.len(),
            stored(definitions@)+stored(conclusions@)+premise.len());
    }
    let bodies = views(&definitions);
    let rows = views(&conclusions);
    if rows.is_empty() {
        return Err(MATCH);
    }
    let t = Expected {
        source: Cursor(target),
        names: &names,
        bodies: &bodies,
        rows: &rows,
        labels: &labels,
        hyp: Cursor(&premise),
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        let d=definitions@.len();
        let h=conclusions@.len();
        let p=stored(definitions@)+stored(conclusions@)+premise.len();
        let n=names@.len()+labels@.len();
        assert(p+24*(d+h)+16*(n+bodies.len()+rows.len())==parsed_bytes(d,h,p));
        // Only a successful source check can reach the scan. Sorting
        // and the scan both establish the tighter declaration bound.
        strict_space(d,h,p,n);
    }
    let mut work = alloc::vec![0usize; CAP];
    file::verify(mmb, t, &mut work)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(t.bodies@.len()>=126);
        assert(checked(target@,mmb@,rows.len()));
    }
    Ok(rows.len())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == ext_equal(a@, b@),
))]
#[inline]
pub(crate) fn same(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    // Most leaf names have two or three bytes. Give the compiler a
    // fixed-size comparison without assuming the name or its contents.
    match a.len() {
        2 => a[0] == b[0] && a[1] == b[1],
        3 => a[0] == b[0] && a[1] == b[1] && a[2] == b[2],
        _ => a == b,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> ({
        let w=suffix(name@,WITNESS@);
        let s=suffix(name@,SOUND@);
        if w.is_some() {
            pending.is_none() && w.unwrap().len()>0 && stem(r.unwrap())==w
        } else if s.is_some() {
            stem(pending)==s && r.unwrap().is_none()
        } else {r.unwrap()==pending}
    }),
))]
fn next_label<'a>(pending: Option<&'a [u8]>, name: &'a [u8]) -> Check<Option<&'a [u8]>> {
    pair(pending, strip(name, &WITNESS), strip(name, &SOUND))
}

// Same suffix policy as omegamm0-core spec.rs, commit 35e5fedc.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (name.len() >= suffix.len() && name@.skip(name.len() - suffix.len()) == suffix@),
        r.is_some() ==> r.unwrap()@ == name@.take(name.len() - suffix.len()),
))]
fn strip<'a>(name: &'a [u8], suffix: &[u8]) -> Option<&'a [u8]> {
    if name.len() < suffix.len() {
        return None;
    }
    let (stem, end) = name.split_at(name.len() - suffix.len());
    if same(end, suffix) {
        Some(stem)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        witness.is_some() ==> (
            r.is_ok() == (pending.is_none() && witness.unwrap().len() > 0)
            && (r.is_ok() ==> r.unwrap() == witness)
        ),
        witness.is_none() && sound.is_some() ==> (
            r.is_ok() == (pending.is_some() && pending.unwrap()@ == sound.unwrap()@)
            && (r.is_ok() ==> r.unwrap().is_none())
        ),
        witness.is_none() && sound.is_none() ==> r == Ok::<Option<&[u8]>, &'static str>(pending),
))]
fn pair<'a>(
    pending: Option<&'a [u8]>,
    witness: Option<&'a [u8]>,
    sound: Option<&[u8]>,
) -> Check<Option<&'a [u8]>> {
    if let Some(stem) = witness {
        if stem.len() == 0 || pending.is_some() {
            return Err("MISSING_WITNESS_PROOF");
        }
        return Ok(Some(stem));
    }
    if let Some(stem) = sound {
        return match pending {
            Some(expected) if same(expected, stem) => Ok(None),
            _ => Err("MISSING_WITNESS_PROOF"),
        };
    }
    Ok(pending)
}
