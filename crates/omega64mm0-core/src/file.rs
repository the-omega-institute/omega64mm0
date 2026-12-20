//! Stripped MM0B layout. Each directory, data section and proof stream is
//! consumed exactly once and in order.
extern crate alloc;
use crate::conversion::{self, VAR};
#[cfg(verus_keep_ghost)]
use crate::conversion::{App, Definition};
use crate::machine::State;
use crate::reader::{Cursor, BOUNDS, CODE};
use crate::text::Expected;
#[cfg(verus_keep_ghost)]
use crate::{machine, reader};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type Check<T> = Result<T, &'static str>;

#[derive(Clone, Copy)]
struct Block<'a> {
    dir: Cursor<'a>,
    body: Cursor<'a>,
    end: usize,
}
#[derive(Clone, Copy)]
struct Layout<'a> {
    terms: Block<'a>,
    theorems: Block<'a>,
    proofs: Cursor<'a>,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn word(b:Seq<u8>,i:int)->int {reader::little(b.skip(i),4)}

spec fn region(b:Seq<u8>,from:int,count:int,v:Block)->bool {
    &&& from+8*count<=v.end<=b.len()
    &&& v.dir.0@==b.subrange(from,from+8*count)
    &&& v.body.0@==b.subrange(from+8*count,v.end as int)
}
spec fn layout(b:Seq<u8>,nt:usize,nh:usize,v:Layout)->bool {
    let a=word(b,20);
    let p=word(b,24);
    &&& 48<=b.len()<=33554432 && nt>=3 && nh>0
    &&& word(b,0)==0x42304d4d && word(b,4)==0x201
    &&& word(b,8)==nt && word(b,12)==nh && word(b,16)==48
    &&& word(b,28)==0 && word(b,32)==0 && word(b,36)==0
    &&& word(b,40)==4 && word(b,44)==0
    &&& a==v.terms.end && p==v.theorems.end
    &&& region(b,48,nt as int,v.terms) && region(b,a,nh as int,v.theorems)
    &&& p+4<=b.len() && word(b,p)==0x02440244
    &&& v.proofs.0@==b.skip(p+4)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> i+4<=b.len() && r.unwrap()==word(b@,i as int),
))]
fn read_word(b: &[u8], i: usize) -> Check<usize> {
    let mut c = Cursor(b);
    c.take(i)?;
    c.number(4)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> from<=to<=b.len() &&
        r.unwrap().0@==b@.subrange(from as int,to as int),
))]
fn range(b: &[u8], from: usize, to: usize) -> Check<Cursor<'_>> {
    if to < from {
        return Err(BOUNDS);
    }
    let mut c = Cursor(b);
    c.take(from)?;
    let data = c.take(to - from)?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(data@,b@.subrange(from as int,to as int)));}
    Ok(Cursor(data))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> r.unwrap().end==end &&
        region(b@,from as int,count as int,r.unwrap()),
))]
fn block(b: &[u8], from: usize, end: usize, count: usize) -> Check<Block<'_>> {
    if end < from || count > (end - from) / 8 {
        return Err(BOUNDS);
    }
    let start = from + 8 * count;
    Ok(Block {
        dir: range(b, from, start)?,
        body: range(b, start, end)?,
        end,
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> layout(b@,nt,nh,r.unwrap()),
))]
fn open(b: &[u8], nt: usize, nh: usize) -> Check<Layout<'_>> {
    if b.len() > 33554432
        || nt < 3
        || nh == 0
        || read_word(b, 0)? != 0x42304d4d
        || read_word(b, 4)? != 0x201
        || read_word(b, 8)? != nt
        || read_word(b, 12)? != nh
        || read_word(b, 16)? != 48
    {
        return Err("invalid MMB header");
    }
    let a = read_word(b, 20)?;
    let p = read_word(b, 24)?;
    if read_word(b, 28)? != 0
        || read_word(b, 32)? != 0
        || read_word(b, 36)? != 0
        || read_word(b, 40)? != 4
        || read_word(b, 44)? != 0
    {
        return Err(BOUNDS);
    }
    let terms = block(b, 48, a, nt)?;
    let theorems = block(b, a, p, nh)?;
    // Two empty public sort declarations.
    if read_word(b, p)? != 0x02440244 {
        return Err(CODE);
    }
    let mut proofs = Cursor(b);
    proofs.take(p + 4)?;
    Ok(Layout {
        terms,
        theorems,
        proofs,
    })
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn arguments(i:usize,thm:bool)->int {
    if thm {0int} else {machine::arity(i)}
}
spec fn result(i:usize,thm:bool)->int {
    if thm || i==2 {0int} else if i<2 {1} else {129}
}
spec fn typed(b:Seq<u8>,j:int,n:int,bit:bool)->bool {
    word(b,8*j)==0 && word(b,8*j+4)==(if bit || j<n-1 {16777216int} else {0})
}
spec fn types(b:Seq<u8>,n:int,bit:bool)->bool {
    &&& 8*n<=b.len()
    &&& forall |j:int| 0<=j<n ==> #[trigger] typed(b,j,n,bit)
}
spec fn signature(b:Block,i:usize,thm:bool,n:usize,out:Block)->bool {
    let d=b.dir.0@;
    let u=b.body.0@;
    let k=if thm {n as int} else {n+1};
    &&& d.len()>=8 && u.len()<=b.end
    &&& n==arguments(i,thm) && n<=64
    &&& reader::little(d,2)==n && reader::little(d.skip(2),2)==result(i,thm)
    &&& word(d,4)==b.end-u.len()
    &&& types(u,k,result(i,thm)!=0)
    &&& out.end==b.end && out.dir.0@==d.skip(8)
    &&& out.body.0@==u.skip(8*k)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> types(b@,n as int,bit),
))]
fn check_types(b: &[u8], n: usize, bit: bool) -> Check<()> {
    if n > 65 {
        return Err(CODE);
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j<=n<=65,8*j<=b.len(),
            forall |k:int| 0<=k<j ==> #[trigger] typed(b@,k,n as int,bit),
        decreases n-j,
    ))]
    while j < n {
        let expected = if bit || j + 1 < n { 16777216 } else { 0 };
        if read_word(b, 8 * j)? != 0 || read_word(b, 8 * j + 4)? != expected {
            return Err("invalid MMB type");
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(typed(b@,j as int,n as int,bit)); }
        j += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> signature(b,i,thm,r.unwrap().0,r.unwrap().1),
))]
fn header(b: Block, i: usize, thm: bool) -> Check<(usize, Block)> {
    let mut next = b;
    let n = if thm {
        0
    } else {
        conversion::arity(i, usize::MAX).ok_or(CODE)?
    };
    let res = if thm || i == 2 {
        0
    } else if i < 2 {
        1
    } else {
        129
    };
    if b.body.0.len() > b.end
        || next.dir.number(2)? != n
        || next.dir.number(2)? != res
        || next.dir.number(4)? != b.end - b.body.0.len()
    {
        return Err("invalid MMB signature");
    }
    let k = if thm { n } else { n + 1 };
    check_types(b.body.0, k, res != 0)?;
    next.body.take(8 * k)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        let d=b.dir.0@;
        assert(ext_equal(d.skip(2).skip(2),d.skip(4)));
        assert(ext_equal(d.skip(4).skip(4),d.skip(8)));
    }
    Ok((n, next))
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn zeros(b:Seq<u8>)->bool {
    forall |i:int| 0<=i<b.len() ==> b[i]==0
}
spec fn aligned(b:Block,used:usize,last:bool,t:Block)->bool {
    let u=b.body.0@;
    let pad=if last {0int} else {(8-(b.end-u.len()+used)%8)%8};
    &&& u.len()<=b.end && used+pad<=u.len()
    &&& zeros(u.skip(used as int).take(pad))
    &&& t.end==b.end && t.dir.0@==b.dir.0@
    &&& t.body.0@==u.skip(used as int).skip(pad)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> zeros(b@),
))]
fn zero(b: &[u8]) -> Check<()> {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j<=b.len(),forall |i:int| 0<=i<j ==> b@[i]==0,
        decreases b.len()-j,
    ))]
    while j < b.len() {
        if b[j] != 0 {
            return Err(BOUNDS);
        }
        j += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> aligned(b,used,last,r.unwrap()),
))]
fn advance(b: Block, used: usize, last: bool) -> Check<Block> {
    let mut t = b;
    if b.body.0.len() > b.end {
        return Err(BOUNDS);
    }
    t.body.take(used)?;
    let pad = if last {
        0
    } else {
        (8 - (b.end - t.body.0.len()) % 8) % 8
    };
    zero(t.body.take(pad)?)?;
    Ok(t)
}

struct Scan<'a, 't> {
    target: Expected<'t>,
    file: Layout<'a>,
    defs: Vec<Cursor<'a>>,
    proj: Vec<usize>,
}

#[cfg(verus_keep_ghost)]
verus! {
// The checked sort order is cleared and reused for the projection.
// Only the larger of sorting and execution is live alongside the caller.
pub(crate) open spec fn scratch(n:int)->int {
    let cap=crate::unify::CAP as int;
    8*cap+24*n+32*(cap+63)+512*(cap+1)
}

pub(crate) proof fn scratch_limit(n:int)
    requires 0<=n<=798908,
    ensures 8*crate::unify::CAP+32*n<=scratch(n)<=163879808,
{
    crate::unify::slot_limit();
}

spec fn scan_bytes(s:Scan,st:State,work:nat)->int {
    8*work+16*s.defs@.len()+8*s.proj@.len()+machine::live_bytes(st,0)
}

proof fn scan_space(s:Scan,st:State,n:usize,work:nat)
    requires s.defs@.len()<=n,s.proj@.len()<=n,n<=798908,work<=crate::unify::CAP,
        machine::slots(st)<=crate::unify::CAP+63,machine::argument_space(st),
    ensures scan_bytes(s,st,work)<=scratch(n as int)<=163879808,
{
    machine::live_bound(st,0);
    scratch_limit(n as int);
}

spec fn slots(p:Seq<usize>,thm:bool)->Seq<usize> {
    if thm {p} else {p.push(VAR)}
}
spec fn part<'a,'t>(s:Scan<'a,'t>,thm:bool)->Block<'a> {
    if thm {s.file.theorems} else {s.file.terms}
}
spec fn proof_bytes(s:Scan)->Seq<u8> {s.file.proofs.0@}
spec fn body(s:Scan)->Seq<u8> {
    let b=proof_bytes(s);
    b.subrange(1+reader::width(b[0]),reader::operand(b))
}

// Walk the declarations in the original stream. Each definition starts
// with its parameters. Each theorem starts with an empty reference table.
pub open spec fn local_stream(b:Seq<u8>,i:nat,nt:nat,total:nat)->bool
    decreases total-i,
{
    if i>=total {i==total && b.len()==5} else {
        let end=reader::operand(b);
        let commands=b.subrange(1+reader::width(b[0]),end);
        let entries=if i<nt {machine::arity(i as usize) as nat} else {0nat};
        &&& reader::declaration(b,if i<nt {5usize} else {6usize})
        &&& if i<3 {commands.len()==0} else {machine::local_refs(commands,entries)}
        &&& local_stream(b.skip(end),i+1,nt,total)
    }
}

pub open spec fn isolated(b:Seq<u8>)->bool {
    let nt=reader::little(b.skip(8),4) as nat;
    let nh=reader::little(b.skip(12),4) as nat;
    local_stream(b.skip(reader::little(b.skip(24),4)+4),0,nt,nt+nh)
}

// The proof section starts after the two sort declarations. Only count
// tags inside each body, excluding declaration headers and the trailer.
pub open spec fn stream_commands(b:Seq<u8>)->int
    decreases b.len(),
{
    if b.len()<=5 {0} else {
        let header=1+reader::width(b[0]);
        let end=reader::operand(b);
        if header<=end<=b.len() {
            crate::unify::commands(b.subrange(header,end),end-header)
                + stream_commands(b.skip(end))
        } else {0}
    }
}

pub open spec fn proof_commands(b:Seq<u8>)->int {
    stream_commands(b.skip(reader::little(b.skip(24),4)+4))
}

spec fn evidence(s:Scan,i:usize,thm:bool,n:usize,u:Block,used:usize,out:Seq<usize>,spent:int)->bool {
    exists |st:State,e:usize,params:Seq<usize>|
        params.len()==n && #[trigger] machine::bound(st,body(s),u.body.0@,s.defs@,thm,
            params,slots(s.proj@,thm),out,e,used,spent)
            && crate::text::corresponds(s.target,i,thm,st,e,n)
}

spec fn row(s:Scan,t:Scan,i:usize,nt:usize,total:usize,n:usize,u:Block,used:usize,spent:int)->bool {
    let thm=i>=nt;
    let b=proof_bytes(s);
    let d=s.defs@;
    let p=s.proj@;
    &&& i<total && nt>=3 && d.len()==if thm {nt as int}else{i as int}
    &&& t.target==s.target
    &&& p.len()==d.len()
    &&& signature(part(s,thm),i,thm,n,u)
    &&& reader::declaration(b,if thm {6usize} else {5usize})
    &&& proof_bytes(t)==b.skip(reader::operand(b))
    &&& part(s,!thm)==part(t,!thm)
    &&& aligned(u,used,i+1==total,part(t,thm))
    &&& if thm {t.defs@==d} else {
        t.defs@.len()==d.len()+1 && t.defs@.take(d.len() as int)==d
            && t.defs@[d.len() as int].0@==u.body.0@.take(used as int)
    }
    &&& if i<3 {
        spent==0 && used==0 && body(s).len()==0 && t.proj@==p.push(VAR)
    } else {
        spent >= (if thm {66int} else {3int}) && evidence(s,i,thm,n,u,used,t.proj@,spent)
    }
}

// Move one theorem with its consumed bytes. The destination directory and
// padding are checked separately because the old last theorem can move.
proof fn moved_evidence(s:Scan,r:Scan,i:usize,j:usize,u:Block,v:Block,used:usize,
    out:Seq<usize>,spent:int)
    requires evidence(s,i,true,0,u,used,out,spent),
        s.defs@==r.defs@,s.proj@==r.proj@,body(s)==body(r),
        s.target.names@==r.target.names@,s.target.hyp.0@==r.target.hyp.0@,
        r.target.names@.len()<=j<r.target.names@.len()+r.target.rows@.len(),
        s.target.rows@[i-s.target.names@.len()].0@==r.target.rows@[j-r.target.names@.len()].0@,
        used<=v.body.0@.len(),u.body.0@.take(used as int)==v.body.0@.take(used as int),
    ensures evidence(r,j,true,0,v,used,out,spent),out==s.proj@,
{
    let (st,e,params)=choose |st:State,e:usize,params:Seq<usize>|
        params.len()==0 && #[trigger] machine::bound(st,body(s),u.body.0@,s.defs@,true,
            params,slots(s.proj@,true),out,e,used,spent)
            && crate::text::corresponds(s.target,i,true,st,e,0);
    crate::text::moved_theorem(s.target,i,r.target,j,st,e);
    crate::unify::prefix(st.arena@,u.body.0@,v.body.0@,params,seq![e],st.hyp,used as int);
    assert(machine::bound(st,body(r),v.body.0@,r.defs@,true,params,
        slots(r.proj@,true),out,e,used,spent));
}

spec fn moved(s:Scan,t:Scan,i:usize,nt:usize,total:usize,u:Block,used:usize,spent:int,
    r:Scan,q:Scan,j:usize,limit:usize,v:Block)->bool {
    &&& row(s,t,i,nt,total,0,u,used,spent)
    &&& nt<=i && nt==s.target.names@.len()
    &&& nt<=j<limit && limit==nt+r.target.rows@.len()
    &&& s.target.names@==r.target.names@ && s.target.hyp.0@==r.target.hyp.0@
    &&& s.target.rows@[i-nt].0@==r.target.rows@[j-nt].0@
    &&& s.defs@==r.defs@ && s.proj@==r.proj@
    &&& q.target==r.target && q.defs@==r.defs@ && q.proj@==r.proj@
    &&& q.file.terms==r.file.terms
    &&& signature(r.file.theorems,j,true,0,v)
    &&& aligned(v,used,j+1==limit,q.file.theorems)
    &&& u.body.0@.take(used as int)==v.body.0@.take(used as int)
    &&& ({
        let n=reader::operand(proof_bytes(s));
        &&& n<=proof_bytes(r).len()
        &&& proof_bytes(s).take(n)==proof_bytes(r).take(n)
        &&& proof_bytes(q)==proof_bytes(r).skip(n)
    })
}

proof fn moved_row(s:Scan,t:Scan,i:usize,nt:usize,total:usize,u:Block,used:usize,spent:int,
    r:Scan,q:Scan,j:usize,limit:usize,v:Block)
    requires moved(s,t,i,nt,total,u,used,spent,r,q,j,limit,v),
    ensures row(r,q,j,nt,limit,0,v,used,spent),
{
    let b=proof_bytes(s);
    let c=proof_bytes(r);
    let n=reader::operand(b);
    let h=1+reader::width(b[0]);
    reader::command_prefix(b,c,n);
    assert(ext_equal(body(s),b.take(n).skip(h)));
    assert(ext_equal(body(r),c.take(n).skip(h)));
    moved_evidence(s,r,i,j,u,v,used,t.proj@,spent);
}

spec fn done(s:Scan,nt:usize)->bool {
    &&& s.file.terms.dir.0@.len()==0 && s.file.terms.body.0@.len()==0
    &&& s.file.theorems.dir.0@.len()==0 && s.file.theorems.body.0@.len()==0
    &&& s.defs@.len()==nt && s.proj@.len()==nt
    &&& proof_bytes(s).len()==5 && zeros(proof_bytes(s))
}
// The amount passed to checks is the exact remaining charge, excluding
// the terminal credit. Each row consumes its recorded portion.
spec fn checks(s:Scan,i:usize,nt:usize,total:usize,fuel:usize)->bool
    decreases total-i,
{
    if i>=total {i==total && fuel==0 && done(s,nt)}
    else {exists |t:Scan,n:usize,u:Block,used:usize,rest:usize|
        #[trigger] row(s,t,i,nt,total,n,u,used,fuel-rest) && checks(t,(i+1) as usize,nt,total,rest)}
}
spec fn remainder(s:Scan,i:usize,nt:usize,total:usize,fuel:usize,left:usize)->bool {
    left<=fuel && checks(s,i,nt,total,(fuel-left) as usize)
}

// The last declaration may fail in bind, or pass it and then fail
// comparison, padding or the directory advance. Only bind spends fuel.
spec fn charged(s:Scan,i:usize,nt:usize,n:usize,u:Block,st:State,params:Seq<usize>,
    fuel:usize,left:usize,err:&str)->bool {
    let thm=i>=nt;
    let p=slots(s.proj@,thm);
    &&& i>=3 && params.len()==n
    &&& signature(part(s,thm),i,thm,n,u)
    &&& reader::declaration(proof_bytes(s),if thm {6usize} else {5usize})
    &&& machine::bind_failure(st,body(s),u.body.0@,s.defs@,thm,params,p,fuel,left,err)
        || exists |out:Seq<usize>,e:usize,used:usize|
            #[trigger] machine::bound(st,body(s),u.body.0@,s.defs@,thm,params,p,out,e,used,fuel-left)
}

// Prefixes use the same row relation as successful files. At end the
// counter is unchanged for an uncharged rejection, including the trailer.
spec fn stops(s:Scan,i:usize,nt:usize,total:usize,fuel:usize,end:usize,left:usize,err:&str)->bool
    decreases total-i,
{
    &&& i<=end<=total && left<=fuel
    &&& if i==end {
        left==fuel || (i<total && exists |n:usize,u:Block,st:State,params:Seq<usize>|
            #[trigger] charged(s,i,nt,n,u,st,params,fuel,left,err))
    } else {
        exists |t:Scan,n:usize,u:Block,used:usize,rest:usize| left<=rest<=fuel
            && #[trigger] row(s,t,i,nt,total,n,u,used,fuel-rest)
            && stops(t,(i+1) as usize,nt,total,rest,end,left,err)
    }
}

pub closed spec fn prefix_debit(b:Seq<u8>,target:Expected,end:usize,left:usize,err:&str)->bool {
    let nt=target.names@.len() as usize;
    let nh=target.rows@.len() as usize;
    &&& crate::text::source(target)
    &&& target.bodies@.len()+3==nt
    &&& end<=nt+nh<=usize::MAX && left<=64*b.len()<=usize::MAX
    &&& exists |s:Scan| s.target==target && layout(b,nt,nh,s.file)
        && s.defs@.len()==0 && s.proj@.len()==0
        && #[trigger] stops(s,0,nt,(nt+nh) as usize,(64*b.len()) as usize,end,left,err)
}

pub closed spec fn settled(b:Seq<u8>,target:Expected,left:usize)->bool {
    &&& left<=64*b.len()
    &&& exact_charge(b,target,(64*b.len()-left) as usize)
}

spec fn exact_charge(b:Seq<u8>,target:Expected,charge:usize)->bool {
    let nt=target.names@.len() as usize;
    let nh=target.rows@.len() as usize;
    &&& crate::text::source(target)
    &&& target.bodies@.len()+3==nt
    &&& nt+nh<=usize::MAX
    &&& exists |s:Scan| s.target==target && layout(b,nt,nh,s.file) && s.defs@.len()==0 && s.proj@.len()==0
        && #[trigger] checks(s,0,nt,(nt+nh) as usize,charge)
}

pub closed spec fn accepted(b:Seq<u8>,target:Expected)->bool {
    exists |left:usize| #[trigger] settled(b,target,left)
}

pub proof fn accepted_source(b:Seq<u8>,t:Expected)
    requires accepted(b,t),
    ensures crate::text::source(t),
{
    let left=choose |left:usize| #[trigger] settled(b,t,left);
}

proof fn start_scan(b:Seq<u8>,target:Expected,scan:Scan,nt:usize,nh:usize,total:usize)
    requires scan.target==target, layout(b,nt,nh,scan.file),
        scan.defs@.len()==0, scan.proj@.len()==0, crate::text::source(target),
        nt==target.names@.len(), nh==target.rows@.len(),
        target.bodies@.len()+3==nt, nt+nh==total, 64*b.len()<=usize::MAX,
    ensures forall |end:usize,left:usize,err:&str|
        #[trigger] stops(scan,0,nt,total,(64*b.len()) as usize,end,left,err)
        ==> prefix_debit(b,target,end,left,err),
        forall |left:usize| #[trigger] remainder(scan,0,nt,total,(64*b.len()) as usize,left)
        ==> settled(b,target,left),
{
    assert forall |end:usize,left:usize,err:&str|
        #[trigger] stops(scan,0,nt,total,(64*b.len()) as usize,end,left,err)
        implies prefix_debit(b,target,end,left,err) by {
        assert((target.names@.len() as usize)==nt && (target.rows@.len() as usize)==nh);
        assert((nt+nh) as usize==total);
    }
    assert forall |left:usize| #[trigger] remainder(scan,0,nt,total,(64*b.len()) as usize,left)
        implies settled(b,target,left) by {
        assert(nt+nh<=usize::MAX);
        assert((target.names@.len() as usize)==nt && (target.rows@.len() as usize)==nh);
        assert((nt+nh) as usize==total);
        assert(exists |s:Scan| s.target==target && layout(b,nt,nh,s.file)
            && s.defs@.len()==0 && s.proj@.len()==0 && #[trigger] checks(s,0,nt,total,(64*b.len()-left) as usize));
        assert(exact_charge(b,target,(64*b.len()-left) as usize));
    }
}

// File-level meaning without cached projections or a board hypothesis.
pub open spec fn definition_at(t:Expected,d:Seq<Definition>,k:int)->bool {
    let b=d[k];
    let index=conversion::expand(d.take(k),b.arena,b.vars,b.root as int);
    &&& 0<=k<t.bodies@.len()
    &&& b.arena.len()<=usize::MAX && b.root<b.arena.len()
    &&& b.vars==machine::arity((k+3) as usize)
    &&& machine::formed(b.arena,k+3,b.vars as int)
    &&& crate::text::spells(b.arena,t.names@,b.vars,t.bodies@[k].0@,seq![b.root])
    &&& index.is_some() && index.unwrap()<b.vars
}

pub open spec fn library(t:Expected,d:Seq<Definition>)->bool {
    forall |k:int| 0<=k<d.len() ==> #[trigger] definition_at(t,d,k)
}

// State the conversion before choosing a row. Its only hypothesis is
// the literal ok board, even if other terms would also reduce to ok.
pub open spec fn derivation(t:Expected,d:Seq<Definition>,body:Seq<u8>,a:Seq<App>,h:usize,e:usize)->bool {
    &&& a.len()<=usize::MAX
    &&& machine::formed(a,t.names@.len() as int,0)
    &&& crate::text::spells(a,t.names@,0,t.hyp.0@,seq![h])
    &&& crate::text::spells(a,t.names@,0,body,seq![e])
    &&& h<a.len() && a[h as int].id==2 && a[h as int].args@.len()==64
    &&& e<a.len() && a[e as int].id==2 && a[e as int].args@.len()==64
    &&& forall |w:int| 0<=w<64 ==> ({
        let x=a[h as int].args@[w];
        let j=#[trigger] a[e as int].args@[w];
        &&& x<h && a[x as int].id==0 && a[x as int].args@.len()==0
        &&& j<e && conversion::expand(d,a,0,j as int)==Some(0usize)
        &&& conversion::expand(d,a,0,x as int)==conversion::expand(d,a,0,j as int)
    })
}

pub open spec fn conclusion_at(t:Expected,d:Seq<Definition>,k:int,a:Seq<App>,h:usize,e:usize)->bool {
    &&& 0<=k<t.rows@.len()
    &&& derivation(t,d,t.rows@[k].0@,a,h,e)
}

pub open spec fn conclusion(t:Expected,d:Seq<Definition>,k:int)->bool {
    exists |a:Seq<App>,h:usize,e:usize| #[trigger] conclusion_at(t,d,k,a,h,e)
}

pub open spec fn complete_library(t:Expected,d:Seq<Definition>)->bool {
    &&& d.len()+3==t.names@.len() && d.len()==t.bodies@.len()
    &&& library(t,d)
    &&& forall |k:int| 0<=k<t.rows@.len() ==> #[trigger] conclusion(t,d,k)
}

#[verifier::opaque]
pub open spec fn expanded(t:Expected)->bool {
    exists |d:Seq<Definition>| #[trigger] complete_library(t,d)
}

pub proof fn inspect_expansion(t:Expected)
    requires expanded(t),
    ensures exists |d:Seq<Definition>| #[trigger] complete_library(t,d),
{
    reveal(expanded);
}

proof fn extend_library(t:Expected,d:Seq<Definition>,b:Definition)
    requires library(t,d), d.len()<t.bodies@.len(),b.arena.len()<=usize::MAX,b.root<b.arena.len(),
        machine::formed(b.arena,d.len() as int+3,b.vars as int),
        crate::text::spells(b.arena,t.names@,b.vars,t.bodies@[d.len() as int].0@,seq![b.root]),
        b.vars==machine::arity((d.len()+3) as usize),
        conversion::expand(d,b.arena,b.vars,b.root as int).is_some(),
        conversion::expand(d,b.arena,b.vars,b.root as int).unwrap()<b.vars,
    ensures library(t,d.push(b)),
{
    assert forall |j:int| 0<=j<d.push(b).len() implies
        #[trigger] definition_at(t,d.push(b),j) by {
        assert(ext_equal(d.push(b).take(j),d.take(j)));
        if j<d.len() {assert(definition_at(t,d,j));}
        else {assert(ext_equal(d.take(j),d));}
    }
}

proof fn board_values(a:Seq<App>,d:Seq<Definition>,p:Seq<usize>,e:usize,h:usize)
    requires machine::formed(a,d.len() as int+3,0),conversion::agrees(d,p),
        h<a.len(),a[h as int].id==2,a[h as int].args@.len()==64,
        conversion::all_ok(a,p,e as int,64),
        forall |w:int| 0<=w<64 ==> ({
            let x=#[trigger] a[h as int].args@[w];
            x<h && a[x as int].id==0 && a[x as int].args@.len()==0
        }),
    ensures forall |w:int| 0<=w<64 ==> ({
        let x=a[h as int].args@[w];
        let j=#[trigger] a[e as int].args@[w];
        &&& x<h && a[x as int].id==0 && a[x as int].args@.len()==0
        &&& j<e && conversion::expand(d,a,0,j as int)==Some(0usize)
        &&& conversion::expand(d,a,0,x as int)==conversion::expand(d,a,0,j as int)
    }),
{
    assert forall |w:int| 0<=w<64 implies ({
        let x=a[h as int].args@[w];
        let j=#[trigger] a[e as int].args@[w];
        &&& x<h && a[x as int].id==0 && a[x as int].args@.len()==0
        &&& j<e && conversion::expand(d,a,0,j as int)==Some(0usize)
        &&& conversion::expand(d,a,0,x as int)==conversion::expand(d,a,0,j as int)
    }) by {
        let j=a[e as int].args@[w];
        let x=a[h as int].args@[w];
        assert(a[x as int].id==0);
        assert(x<a.len() && a[x as int].args@.len()==0);
        conversion::literal_ok(d,a,x as int);
        conversion::expansion(d,p,a,0,j as int,0);
    }
}

proof fn charge_row(s:Scan,t:Scan,i:usize,nt:usize,total:usize,n:usize,u:Block,used:usize,spent:int)
    requires row(s,t,i,nt,total,n,u,used,spent),
        proof_bytes(t).len()>=5,
    ensures proof_bytes(s).len()>5,
        i>=3 ==> machine::local_refs(body(s),if i<nt {machine::arity(i) as nat} else {0nat}),
        stream_commands(proof_bytes(s)) >= stream_commands(proof_bytes(t)) + if i<3 {0int} else {1int},
        stream_commands(proof_bytes(s)) + (if i<3 {0int} else if i<nt {2int} else {65int})
            <= spent + stream_commands(proof_bytes(t)),
{
    let p=proof_bytes(s);
    let k=crate::unify::commands(body(s),body(s).len() as int);
    assert(stream_commands(p)==k+stream_commands(proof_bytes(t)));
    if i>=3 {
        let thm=i>=nt;
        let (st,e,params)=choose |st:State,e:usize,params:Seq<usize>|
            params.len()==n && #[trigger] machine::bound(st,body(s),u.body.0@,s.defs@,thm,
                params,slots(s.proj@,thm),t.proj@,e,used,spent)
                && crate::text::corresponds(s.target,i,thm,st,e,n);
        let matching=crate::unify::commands(u.body.0@,used as int);
        let reduction=machine::reduction_cost(st,slots(s.proj@,thm),thm,e);
        assert(s.defs@.len()==if thm {nt as int} else {i as int});
        machine::paid_tags(body(s),thm,s.defs@,st,e,spent-matching-reduction);
    }
}

// The measures cover disjoint consumed ranges. Directory entries and
// padding do not need to provide any extra fuel.
spec fn remaining_bytes(s:Scan)->nat {
    proof_bytes(s).len() + s.file.terms.body.0@.len() + s.file.theorems.body.0@.len()
}

proof fn row_ceiling(s:Scan,t:Scan,i:usize,nt:usize,total:usize,n:usize,u:Block,used:usize,spent:int)
    requires row(s,t,i,nt,total,n,u,used,spent),machine::short_definitions(s.defs@),
    ensures spent<=64*(remaining_bytes(s)-remaining_bytes(t)),
{
    let thm=i>=nt;
    let d=s.defs@;
    let bytes=reader::operand(proof_bytes(s));
    assert(body(s).len()+1<=bytes);
    assert(proof_bytes(t).len()+bytes==proof_bytes(s).len());
    assert(part(s,thm).body.0@.len()>=u.body.0@.len());
    assert(part(t,thm).body.0@.len()+used<=u.body.0@.len());
    if i>=3 {
        let (st,e,params)=choose |st:State,e:usize,params:Seq<usize>|
            params.len()==n && #[trigger] machine::bound(st,body(s),u.body.0@,d,thm,
                params,slots(s.proj@,thm),t.proj@,e,used,spent)
                && crate::text::corresponds(s.target,i,thm,st,e,n);
        let p=slots(s.proj@,thm);
        let matching=crate::unify::commands(u.body.0@,used as int);
        let reduction=machine::reduction_cost(st,p,thm,e);
        assert(d.len()==s.defs.len());
        assert(p.len()==if thm {nt as int} else {i+1});
        machine::body_ceiling(st,body(s),d,p,thm,e,spent-matching-reduction);
        crate::unify::at_most_bytes(u.body.0@,used as int);
        assert(spent<=64*bytes+used);
    }
}

// Each entry is the actual charge of one accepted row, in file order.
spec fn charges(s:Scan,i:usize,nt:usize,total:usize,c:Seq<usize>)->bool
    decreases total-i,
{
    if i>=total {i==total && c.len()==0 && done(s,nt)}
    else {c.len()>0 && exists |t:Scan,n:usize,u:Block,used:usize|
        #[trigger] row(s,t,i,nt,total,n,u,used,c[0] as int)
        && charges(t,(i+1) as usize,nt,total,c.skip(1))}
}

proof fn prepend_charge(s:Scan,t:Scan,i:usize,nt:usize,total:usize,n:usize,u:Block,used:usize,
    amount:usize,tail:Seq<usize>)
    requires row(s,t,i,nt,total,n,u,used,amount as int),
        charges(t,(i+1) as usize,nt,total,tail),
    ensures charges(s,i,nt,total,seq![amount]+tail),
        total_cost(seq![amount]+tail)==amount+total_cost(tail),
{
    let c=seq![amount]+tail;
    assert(ext_equal(c.skip(1),tail));
    assert(row(s,t,i,nt,total,n,u,used,c[0] as int));
    assert(charges(t,(i+1) as usize,nt,total,c.skip(1)));
    assert(exists |next:Scan,k:usize,v:Block,j:usize|
        #[trigger] row(s,next,i,nt,total,k,v,j,c[0] as int)
        && charges(next,(i+1) as usize,nt,total,c.skip(1)));
}

pub open spec fn debit(c:Seq<usize>,budget:nat)->Option<nat>
    decreases c.len(),
{
    if c.len()==0 {Some(budget)}
    else if c[0]>budget {None}
    else {debit(c.skip(1),(budget-c[0]) as nat)}
}

pub open spec fn total_cost(c:Seq<usize>)->nat
    decreases c.len(),
{
    if c.len()==0 {0} else {c[0] as nat + total_cost(c.skip(1))}
}

pub proof fn threshold(c:Seq<usize>,budget:nat)
    ensures debit(c,budget)==if budget<total_cost(c) {None}
        else {Some((budget-total_cost(c)) as nat)},
    decreases c.len(),
{
    if c.len()>0 && budget>=c[0] {
        threshold(c.skip(1),(budget-c[0]) as nat);
    }
}

// Include the final attempt (zero on an uncharged header or trailer).
// The same whole-row payments and the same debit function are used on
// both sides of the acceptance boundary.
spec fn partial_charges(s:Scan,i:usize,nt:usize,total:usize,end:usize,left:usize,
    err:&str,c:Seq<usize>)->bool
    decreases total-i,
{
    &&& i<=end<=total && c.len()==end-i+1
    &&& if i==end {
        c[0]==0 || (i<total && c[0]+left<=usize::MAX && exists |n:usize,u:Block,st:State,params:Seq<usize>|
            #[trigger] charged(s,i,nt,n,u,st,params,(c[0]+left) as usize,left,err))
    } else {
        exists |t:Scan,n:usize,u:Block,used:usize|
            #[trigger] row(s,t,i,nt,total,n,u,used,c[0] as int)
            && partial_charges(t,(i+1) as usize,nt,total,end,left,err,c.skip(1))
    }
}

proof fn account_stop(s:Scan,i:usize,nt:usize,total:usize,fuel:usize,end:usize,left:usize,err:&str)
    requires stops(s,i,nt,total,fuel,end,left,err),
    ensures exists |c:Seq<usize>| #[trigger] partial_charges(s,i,nt,total,end,left,err,c)
        && total_cost(c)+left==fuel,
    decreases total-i,
{
    hide(row);
    hide(charged);
    if i==end {
        let c=seq![(fuel-left) as usize];
        assert((c[0]+left) as usize==fuel);
        assert(partial_charges(s,i,nt,total,end,left,err,c));
        assert(total_cost(c.skip(1))==0);
        assert(total_cost(c)+left==fuel);
    } else {
        let (t,n,u,used,rest)=choose |t:Scan,n:usize,u:Block,used:usize,rest:usize| left<=rest<=fuel
            && #[trigger] row(s,t,i,nt,total,n,u,used,fuel-rest)
            && stops(t,(i+1) as usize,nt,total,rest,end,left,err);
        account_stop(t,(i+1) as usize,nt,total,rest,end,left,err);
        let tail=choose |c:Seq<usize>| #[trigger] partial_charges(t,(i+1) as usize,nt,total,end,left,err,c)
            && total_cost(c)+left==rest;
        let c=seq![(fuel-rest) as usize]+tail;
        assert(ext_equal(c.skip(1),tail));
        assert(row(s,t,i,nt,total,n,u,used,c[0] as int));
        assert(partial_charges(s,i,nt,total,end,left,err,c));
        assert(total_cost(c)+left==fuel);
    }
}

proof fn prefix_account(b:Seq<u8>,target:Expected,end:usize,left:usize,err:&str)
    requires prefix_debit(b,target,end,left,err),
    ensures ({
        let nt=target.names@.len() as usize;
        let nh=target.rows@.len() as usize;
        exists |s:Scan,c:Seq<usize>| s.target==target && layout(b,nt,nh,s.file)
            && s.defs@.len()==0 && s.proj@.len()==0
            && #[trigger] partial_charges(s,0,nt,(nt+nh) as usize,end,left,err,c)
            && c.len()==end+1 && total_cost(c)+left==64*b.len()
            && debit(c,64*b.len())==Some(left as nat)
    }),
{
    let nt=target.names@.len() as usize;
    let nh=target.rows@.len() as usize;
    let total=(nt+nh) as usize;
    let fuel=(64*b.len()) as usize;
    let s=choose |s:Scan| s.target==target && layout(b,nt,nh,s.file)
        && s.defs@.len()==0 && s.proj@.len()==0
        && #[trigger] stops(s,0,nt,total,fuel,end,left,err);
    account_stop(s,0,nt,total,fuel,end,left,err);
    let c=choose |c:Seq<usize>| #[trigger] partial_charges(s,0,nt,total,end,left,err,c)
        && total_cost(c)+left==fuel;
    threshold(c,64*b.len());
}

pub closed spec fn recorded(b:Seq<u8>,target:Expected,c:Seq<usize>)->bool {
    let nt=target.names@.len() as usize;
    let nh=target.rows@.len() as usize;
    &&& crate::text::source(target)
    &&& target.bodies@.len()+3==nt && nt+nh<=usize::MAX
    &&& exists |s:Scan| s.target==target && layout(b,nt,nh,s.file)
        && s.defs@.len()==0 && s.proj@.len()==0
        && #[trigger] charges(s,0,nt,(nt+nh) as usize,c)
}

// Replay the same rows, using their recorded costs as the fuel split.
// A charge vector alone is not evidence: the directory, proof stream,
// definition environment and target must all match the original scan.
proof fn replay_charges(s:Scan,i:usize,nt:usize,total:usize,c:Seq<usize>)
    requires charges(s,i,nt,total,c),i<=total,total_cost(c)<=usize::MAX,
    ensures checks(s,i,nt,total,total_cost(c) as usize),c.len()==total-i,
    decreases total-i,
{
    hide(row);
    if i<total {
        let (t,n,u,used)=choose |t:Scan,n:usize,u:Block,used:usize|
            #[trigger] row(s,t,i,nt,total,n,u,used,c[0] as int)
            && charges(t,(i+1) as usize,nt,total,c.skip(1));
        let tail=total_cost(c.skip(1)) as usize;
        let charge=total_cost(c) as usize;
        assert(charge==c[0]+tail);
        replay_charges(t,(i+1) as usize,nt,total,c.skip(1));
        assert(remainder(t,(i+1) as usize,nt,total,tail,0));
        link(s,t,i,nt,total,n,u,used,charge,tail);
        assert(remainder(s,i,nt,total,charge,0));
    }
}

// The reverse direction of account concerns the file judgment. It
// assumes no prior success, but requires a complete ordered derivation.
pub proof fn settle_recorded(b:Seq<u8>,target:Expected,c:Seq<usize>)
    requires recorded(b,target,c),total_cost(c)<=64*b.len(),
    ensures accepted(b,target),settled(b,target,(64*b.len()-total_cost(c)) as usize),
        debit(c,64*b.len())==Some((64*b.len()-total_cost(c)) as nat),
        debit(c,total_cost(c))==Some(0nat),
        total_cost(c)>0 ==> debit(c,(total_cost(c)-1) as nat).is_none(),
        c.len()==target.names@.len()+target.rows@.len(),
{
    let nt=target.names@.len() as usize;
    let nh=target.rows@.len() as usize;
    let total=(nt+nh) as usize;
    let s=choose |s:Scan| s.target==target && layout(b,nt,nh,s.file)
        && s.defs@.len()==0 && s.proj@.len()==0
        && #[trigger] charges(s,0,nt,total,c);
    let left=(64*b.len()-total_cost(c)) as usize;
    assert(64*b.len()<=usize::MAX);
    assert(target.names.len()==nt && target.rows.len()==nh);
    replay_charges(s,0,nt,total,c);
    start_scan(b,target,s,nt,nh,total);
    assert(remainder(s,0,nt,total,(64*b.len()) as usize,left));
    assert(settled(b,target,left));
    threshold(c,64*b.len());
    threshold(c,total_cost(c));
    if total_cost(c)>0 {threshold(c,(total_cost(c)-1) as nat);}
}

// Subtract the type records from the distance to the next directory
// offset. Include any alignment padding, using the section end at the last
// definition. This sufficient condition does not change file acceptance.
pub open spec fn compact_directory(dir:Seq<u8>,end:int,i:int,nt:int)->bool
    decreases nt-i,
{
    if i>=nt {i==nt && dir.len()==0} else {
        let next=if i+1==nt {end} else {reader::little(dir.skip(8).skip(4),4)};
        &&& dir.len()==8*(nt-i)
        &&& i<3 || next-reader::little(dir.skip(4),4)-8*(machine::arity(i as usize)+1)<=63
        &&& compact_directory(dir.skip(8),end,i+1,nt)
    }
}

spec fn directory(s:Scan,i:usize,nt:usize)->bool {
    let b=s.file.terms;
    compact_directory(b.dir.0@,b.end as int,if i<nt {i as int} else {nt as int},nt as int)
}

// A forged next offset can make a definition look shorter than it is.
// In that case the next header fails before the definition can be used.
spec fn ready(s:Scan,i:usize,nt:usize)->bool {
    let b=s.file.terms;
    i>=nt || word(b.dir.0@,4)==b.end-b.body.0@.len()
}

spec fn compact_scan(s:Scan,i:usize,nt:usize)->bool {
    directory(s,i,nt) && (ready(s,i,nt) ==> machine::short_definitions(s.defs@))
}

spec fn compact_input(b:Seq<u8>,nt:usize)->bool {
    compact_directory(b.subrange(48,48+8*nt),word(b,20),0,nt as int)
}

proof fn compact_row(s:Scan,t:Scan,i:usize,nt:usize,total:usize,n:usize,u:Block,used:usize,spent:int)
    requires row(s,t,i,nt,total,n,u,used,spent),compact_scan(s,i,nt),
    ensures compact_scan(t,(i+1) as usize,nt),
        spent<=64*(remaining_bytes(s)-remaining_bytes(t)),
{
    assert(ready(s,i,nt));
    row_ceiling(s,t,i,nt,total,n,u,used,spent);
    let j=(i+1) as usize;
    if i<nt {
        let a=s.file.terms;
        let b=t.file.terms;
        assert(b.dir.0@==a.dir.0@.skip(8));
        if ready(t,j,nt) {
            if i>=3 {
                assert(b.end==a.end);
                assert(b.body.0@.len()+used+8*(n+1)<=a.body.0@.len());
                assert(used<=63);
                let decl=t.defs@[i as int].0@;
                assert(decl.len()==used);
                crate::unify::at_most_bytes(decl,used as int);
            }
            assert forall |k:int| 3<=k<t.defs@.len() implies
                machine::tags((#[trigger] t.defs@[k]).0@)<=63 by {
                if k<i {assert(t.defs@[k]==s.defs@[k]);}
            }
        }
    }
    assert(directory(t,j,nt));
}

proof fn charges_ceiling(s:Scan,i:usize,nt:usize,total:usize,c:Seq<usize>)
    requires charges(s,i,nt,total,c),i<=total,nt<=total,
        compact_scan(s,i,nt),
    ensures total_cost(c)<=64*remaining_bytes(s),
    decreases total-i,
{
    if i<total {
        let (t,n,u,used)=choose |t:Scan,n:usize,u:Block,used:usize|
            #[trigger] row(s,t,i,nt,total,n,u,used,c[0] as int)
                && charges(t,(i+1) as usize,nt,total,c.skip(1));
        compact_row(s,t,i,nt,total,n,u,used,c[0] as int);
        charges_ceiling(t,(i+1) as usize,nt,total,c.skip(1));
    }
}

pub proof fn compact_budget(b:Seq<u8>,target:Expected,c:Seq<usize>)
    requires recorded(b,target,c),
        compact_directory(b.subrange(48,48+8*(target.names@.len() as int)),reader::little(b.skip(20),4),
            0,target.names@.len() as int),
    ensures total_cost(c)<=64*b.len(),accepted(b,target),
        settled(b,target,(64*b.len()-total_cost(c)) as usize),
{
    let nt=target.names@.len() as usize;
    let nh=target.rows@.len() as usize;
    let s=choose |s:Scan| s.target==target && layout(b,nt,nh,s.file)
        && s.defs@.len()==0 && s.proj@.len()==0
        && #[trigger] charges(s,0,nt,(nt+nh) as usize,c);
    assert(nt==target.names.len() && nh==target.rows.len());
    assert(remaining_bytes(s)<=b.len());
    charges_ceiling(s,0,nt,(nt+nh) as usize,c);
    settle_recorded(b,target,c);
}

// Definitions are checked once in place. Only theorem rows may come from
// other positions. The destination still owns every header and all padding.
spec fn copied(r:Scan,q:Scan,j:usize,nt:usize,limit:usize,cost:usize)->bool {
    if j<nt {
        exists |n:usize,u:Block,used:usize| #[trigger] row(r,q,j,nt,limit,n,u,used,cost as int)
    } else {
        exists |s:Scan,t:Scan,i:usize,total:usize,u:Block,used:usize,v:Block|
            #[trigger] moved(s,t,i,nt,total,u,used,cost as int,r,q,j,limit,v)
    }
}

spec fn assembled(r:Scan,j:usize,nt:usize,limit:usize,c:Seq<usize>)->bool
    decreases limit-j,
{
    if j>=limit {j==limit && c.len()==0 && done(r,nt)}
    else {c.len()>0 && exists |q:Scan| #[trigger] copied(r,q,j,nt,limit,c[0])
        && assembled(q,(j+1) as usize,nt,limit,c.skip(1))}
}

proof fn assembled_charges(r:Scan,j:usize,nt:usize,limit:usize,c:Seq<usize>)
    requires assembled(r,j,nt,limit,c),
    ensures charges(r,j,nt,limit,c),c.len()==limit-j,
    decreases limit-j,
{
    if j<limit {
        let q=choose |q:Scan| #[trigger] copied(r,q,j,nt,limit,c[0])
            && assembled(q,(j+1) as usize,nt,limit,c.skip(1));
        assembled_charges(q,(j+1) as usize,nt,limit,c.skip(1));
        if j<nt {
            let (n,u,used)=choose |n:usize,u:Block,used:usize|
                #[trigger] row(r,q,j,nt,limit,n,u,used,c[0] as int);
            prepend_charge(r,q,j,nt,limit,n,u,used,c[0],c.skip(1));
        } else {
            let (s,t,i,total,u,used,v)=choose |s:Scan,t:Scan,i:usize,total:usize,u:Block,used:usize,v:Block|
                #[trigger] moved(s,t,i,nt,total,u,used,c[0] as int,r,q,j,limit,v);
            moved_row(s,t,i,nt,total,u,used,c[0] as int,r,q,j,limit,v);
            prepend_charge(r,q,j,nt,limit,0,v,used,c[0],c.skip(1));
        }
        assert(ext_equal(seq![c[0]]+c.skip(1),c));
    }
}

pub closed spec fn assembled_file(b:Seq<u8>,target:Expected,c:Seq<usize>)->bool {
    let nt=target.names@.len() as usize;
    let nh=target.rows@.len() as usize;
    &&& crate::text::source(target)
    &&& target.bodies@.len()+3==nt && nt+nh<=usize::MAX
    &&& exists |s:Scan| s.target==target && layout(b,nt,nh,s.file)
        && s.defs@.len()==0 && s.proj@.len()==0
        && #[trigger] assembled(s,0,nt,(nt+nh) as usize,c)
}

// An unchanged declaration is the special case where both positions agree.
proof fn reuse_charges(s:Scan,i:usize,nt:usize,total:usize,c:Seq<usize>)
    requires charges(s,i,nt,total,c),nt==s.target.names@.len(),total==nt+s.target.rows@.len(),
    ensures assembled(s,i,nt,total,c),
    decreases total-i,
{
    if i<total {
        let (t,n,u,used)=choose |t:Scan,n:usize,u:Block,used:usize|
            #[trigger] row(s,t,i,nt,total,n,u,used,c[0] as int)
            && charges(t,(i+1) as usize,nt,total,c.skip(1));
        if i>=nt {
            assert(n==0);
            moved_evidence(s,s,i,i,u,u,used,t.proj@,c[0] as int);
            assert(moved(s,t,i,nt,total,u,used,c[0] as int,s,t,i,total,u));
        }
        assert(copied(s,t,i,nt,total,c[0]));
        reuse_charges(t,(i+1) as usize,nt,total,c.skip(1));
        assert(exists |q:Scan| #[trigger] copied(s,q,i,nt,total,c[0])
            && assembled(q,(i+1) as usize,nt,total,c.skip(1)));
    }
}

pub proof fn reuse_recorded(b:Seq<u8>,target:Expected,c:Seq<usize>)
    requires recorded(b,target,c),
    ensures assembled_file(b,target,c),
{
    let nt=target.names@.len() as usize;
    let nh=target.rows@.len() as usize;
    let s=choose |s:Scan| s.target==target && layout(b,nt,nh,s.file)
        && s.defs@.len()==0 && s.proj@.len()==0
        && #[trigger] charges(s,0,nt,(nt+nh) as usize,c);
    assert(nt==target.names.len() && nh==target.rows.len());
    reuse_charges(s,0,nt,(nt+nh) as usize,c);
}

proof fn split_cost(c:Seq<usize>,n:int)
    requires 0<=n<=c.len(),
    ensures total_cost(c)==total_cost(c.take(n))+total_cost(c.skip(n)),
    decreases n,
{
    if n==0 {
        assert(ext_equal(c.skip(0),c));
    } else {
        split_cost(c.skip(1),n-1);
        assert(ext_equal(c.skip(1).take(n-1),c.take(n).skip(1)));
        assert(ext_equal(c.skip(1).skip(n-1),c.skip(n)));
    }
}

pub proof fn settle_assembled(b:Seq<u8>,target:Expected,c:Seq<usize>)
    requires assembled_file(b,target,c),
    ensures recorded(b,target,c),c.len()==target.names@.len()+target.rows@.len(),
        total_cost(c)==total_cost(c.take(target.names@.len() as int))
            +total_cost(c.skip(target.names@.len() as int)),
        total_cost(c)<=64*b.len() ==> accepted(b,target)
            && settled(b,target,(64*b.len()-total_cost(c)) as usize),
        total_cost(c)>64*b.len() ==> debit(c,64*b.len()).is_none(),
{
    let nt=target.names@.len() as usize;
    let nh=target.rows@.len() as usize;
    let s=choose |s:Scan| s.target==target && layout(b,nt,nh,s.file)
        && s.defs@.len()==0 && s.proj@.len()==0
        && #[trigger] assembled(s,0,nt,(nt+nh) as usize,c);
    assembled_charges(s,0,nt,(nt+nh) as usize,c);
    split_cost(c,nt as int);
    assert(nt==target.names.len() && nh==target.rows.len());
    assert(recorded(b,target,c));
    if total_cost(c)<=64*b.len() {
        settle_recorded(b,target,c);
    } else {
        threshold(c,64*b.len());
    }
}

proof fn charge_stream(s:Scan,i:usize,nt:usize,total:usize,charge:usize)
    requires checks(s,i,nt,total,charge), 3<=nt<=total, i<=total,
    ensures proof_bytes(s).len()>=5,
        local_stream(proof_bytes(s),i as nat,nt as nat,total as nat),
        exists |c:Seq<usize>| #[trigger] charges(s,i,nt,total,c)
            && c.len()==total-i && total_cost(c)==charge,
        ({
            let defs=if i<3 {nt-3} else if i<nt {nt-i} else {0int};
            let theorems=if i<nt {total-nt} else {total-i};
            let commands=stream_commands(proof_bytes(s));
            &&& defs+theorems<=commands
            &&& commands+2*defs+65*theorems<=charge
        }),
    decreases total-i,
{
    if i<total {
        let (t,n,u,used,rest)=choose |t:Scan,n:usize,u:Block,used:usize,rest:usize|
            #[trigger] row(s,t,i,nt,total,n,u,used,charge-rest) && checks(t,(i+1) as usize,nt,total,rest);
        charge_stream(t,(i+1) as usize,nt,total,rest);
        charge_row(s,t,i,nt,total,n,u,used,charge-rest);
        assert(reader::declaration(proof_bytes(s),if i<nt {5usize} else {6usize}));
        let tail=choose |c:Seq<usize>| #[trigger] charges(t,(i+1) as usize,nt,total,c)
            && c.len()==total-(i+1) && total_cost(c)==rest;
        assert(rest<=charge);
        prepend_charge(s,t,i,nt,total,n,u,used,(charge-rest) as usize,tail);
        assert(total_cost(seq![(charge-rest) as usize]+tail)==charge);
    } else {
        assert(charges(s,i,nt,total,Seq::empty()));
        assert(total_cost(Seq::empty())==charge);
    }
}

pub proof fn account(b:Seq<u8>,target:Expected,left:usize)
    requires settled(b,target,left),
    ensures left<=64*b.len(), isolated(b),
        exists |c:Seq<usize>| #[trigger] recorded(b,target,c)
            && c.len()==target.names@.len()+target.rows@.len()
            && total_cost(c)+left==64*b.len() && debit(c,64*b.len())==Some(left as nat),
        target.bodies@.len()+target.rows@.len()<=proof_commands(b),
        proof_commands(b)+2*target.bodies@.len()+65*target.rows@.len()+left<=64*b.len(),
{
    let nt=target.names@.len() as usize;
    let nh=target.rows@.len() as usize;
    let charge=(64*b.len()-left) as usize;
    let s=choose |s:Scan| s.target==target && layout(b,nt,nh,s.file)
        && s.defs@.len()==0 && s.proj@.len()==0 && #[trigger] checks(s,0,nt,(nt+nh) as usize,charge);
    assert(target.names.len()==nt && target.rows.len()==nh);
    assert(64*b.len()<=usize::MAX);
    charge_stream(s,0,nt,(nt+nh) as usize,charge);
    let c=choose |c:Seq<usize>| #[trigger] charges(s,0,nt,(nt+nh) as usize,c)
        && c.len()==nt+nh && total_cost(c)==charge;
    assert(recorded(b,target,c));
    threshold(c,64*b.len());
}

// The file judgment holds exactly when a full replay has enough fuel.
// The witness must satisfy recorded, including the end of every section.
pub proof fn budget_exact(b:Seq<u8>,target:Expected)
    ensures accepted(b,target) <==> exists |c:Seq<usize>| #[trigger] recorded(b,target,c)
        && debit(c,64*b.len()).is_some(),
{
    if accepted(b,target) {
        let left=choose |left:usize| #[trigger] settled(b,target,left);
        account(b,target,left);
        let c=choose |c:Seq<usize>| #[trigger] recorded(b,target,c)
            && c.len()==target.names@.len()+target.rows@.len()
            && total_cost(c)+left==64*b.len() && debit(c,64*b.len())==Some(left as nat);
        assert(debit(c,64*b.len()).is_some());
    } else if exists |c:Seq<usize>| #[trigger] recorded(b,target,c) && debit(c,64*b.len()).is_some() {
        let c=choose |c:Seq<usize>| #[trigger] recorded(b,target,c) && debit(c,64*b.len()).is_some();
        threshold(c,64*b.len());
        settle_recorded(b,target,c);
    }
}

proof fn expand_theorems(s:Scan,i:usize,nt:usize,total:usize,d:Seq<Definition>,fuel:usize)
    requires checks(s,i,nt,total,fuel),crate::text::source(s.target),
        nt<=i<=total,nt==s.target.names@.len(),
        d.len()+3==nt,conversion::agrees(d,s.proj@),
    ensures 66*(total-i)<=fuel,
        forall |k:int| i-nt<=k<total-nt ==> #[trigger] conclusion(s.target,d,k),
    decreases total-i,
{
    if i<total {
        let (t,n,u,used,rest)=choose |t:Scan,n:usize,u:Block,used:usize,rest:usize|
            #[trigger] row(s,t,i,nt,total,n,u,used,fuel-rest) && checks(t,(i+1) as usize,nt,total,rest);
        assert(evidence(s,i,true,n,u,used,t.proj@,fuel-rest));
        let (st,e,params)=choose |st:State,e:usize,params:Seq<usize>|
            params.len()==n && #[trigger] machine::bound(st,body(s),u.body.0@,s.defs@,true,
                params,slots(s.proj@,true),t.proj@,e,used,fuel-rest)
                && crate::text::corresponds(s.target,i,true,st,e,n);
        machine::checked_shape(body(s),true,s.defs@,st,e);
        crate::text::result_spelling(s.target,i,true,st,e,n);
        crate::text::premise_shape(s.target,i,st,e);
        let h=st.hyp.unwrap();
        let a=st.arena@;
        assert(a.len()==st.arena.len());
        board_values(a,d,s.proj@,e,h);
        assert(conclusion_at(s.target,d,i-nt,a,h,e));
        assert(conclusion(s.target,d,i-nt));
        expand_theorems(t,(i+1) as usize,nt,total,d,rest);
    }
}

// Preserve the actual projection vector at the definition/theorem boundary.
// A new board may reuse it for different operands and theorem labels.
pub open(in crate) spec fn projected_library(t:Expected)->bool {
    exists |d:Seq<Definition>,p:Vec<usize>| #[trigger] complete_library(t,d)
        && #[trigger] conversion::agrees(d,p@) && p@.len()==d.len()+3
}

proof fn expand_definitions(s:Scan,i:usize,nt:usize,total:usize,d:Seq<Definition>,fuel:usize)
    requires checks(s,i,nt,total,fuel),crate::text::source(s.target),
        i<=nt,nt>=3,nt==s.target.names@.len(),
        nt==s.target.bodies@.len()+3,total==nt+s.target.rows@.len(),
        s.proj@.len()==i, d.len()==if i<3 {0int} else {i-3},
        conversion::agrees(d,s.proj@), library(s.target,d),
    ensures expanded(s.target),projected_library(s.target),
        3*(nt-(if i<3 {3int} else {i as int})) + 66*(total-nt) <= fuel,
    decreases nt-i,
{
    if i==nt {
        expand_theorems(s,nt,nt,total,d,fuel);
        reveal(expanded);
        assert(complete_library(s.target,d));
        assert(exists |v:Seq<Definition>,p:Vec<usize>| #[trigger] complete_library(s.target,v)
            && #[trigger] conversion::agrees(v,p@) && p@.len()==v.len()+3);
        return;
    }
    let (t,n,u,used,rest)=choose |t:Scan,n:usize,u:Block,used:usize,rest:usize|
        #[trigger] row(s,t,i,nt,total,n,u,used,fuel-rest) && checks(t,(i+1) as usize,nt,total,rest);
    if i<3 {
        expand_definitions(t,(i+1) as usize,nt,total,d,rest);
    } else {
        assert(evidence(s,i,false,n,u,used,t.proj@,fuel-rest));
        let (st,e,params)=choose |st:State,e:usize,params:Seq<usize>|
            params.len()==n && #[trigger] machine::bound(st,body(s),u.body.0@,s.defs@,false,
                params,slots(s.proj@,false),t.proj@,e,used,fuel-rest)
                && crate::text::corresponds(s.target,i,false,st,e,n);
        machine::checked_shape(body(s),false,s.defs@,st,e);
        crate::text::result_spelling(s.target,i,false,st,e,n);
        let b=Definition{arena:st.arena@,root:e,vars:n};
        let p=s.proj@;
        let q=t.proj@;
        assert(ext_equal(q.take(i as int),p));
        assert forall |h:int| 3<=h<d.len()+3 implies
            #[trigger] conversion::projection(d,p.push(VAR),h) by {
            assert(conversion::projection(d,p,h));
            assert(p.push(VAR)[h]==p[h]);
        }
        conversion::expansion(d,p.push(VAR),b.arena,n,e as int,q[i as int]);
        conversion::extend(d,p,b,q);
        assert(st.arena.len()==b.arena.len());
        extend_library(s.target,d,b);
        expand_definitions(t,(i+1) as usize,nt,total,d.push(b),rest);
    }
}

// Each definition and theorem must fit the single budget of the supplied
// file. The first three primitive declarations have no proof commands.
pub proof fn sound(b:Seq<u8>,target:Expected)
    requires accepted(b,target),
    ensures expanded(target),projected_library(target),isolated(b),
        exists |left:usize| #[trigger] settled(b,target,left),
        target.bodies@.len()+target.rows@.len()<=proof_commands(b),
        proof_commands(b)+2*target.bodies@.len()+65*target.rows@.len()<=64*b.len(),
        3*target.bodies@.len() + 66*target.rows@.len() <= 64*b.len(),
        48<=b.len()<=33554432,
{
    let nt=target.names@.len() as usize;
    let nh=target.rows@.len() as usize;
    assert(target.names.len()==nt && target.rows.len()==nh);
    let left=choose |left:usize| #[trigger] settled(b,target,left);
    account(b,target,left);
    let charge=(64*b.len()-left) as usize;
    let s=choose |s:Scan| s.target==target && layout(b,nt,nh,s.file)
        && s.defs@.len()==0 && s.proj@.len()==0 && #[trigger] checks(s,0,nt,(nt+nh) as usize,charge);
    assert(64*b.len() <= usize::MAX);
    expand_definitions(s,0,nt,(nt+nh) as usize,Seq::empty(),charge);
}

proof fn link(s:Scan,t:Scan,i:usize,nt:usize,total:usize,n:usize,u:Block,used:usize,fuel:usize,rest:usize)
    requires row(s,t,i,nt,total,n,u,used,fuel-rest), rest<=fuel,
    ensures forall |end:usize,left:usize,err:&str|
        #[trigger] stops(t,(i+1) as usize,nt,total,rest,end,left,err)
        ==> stops(s,i,nt,total,fuel,end,left,err),
        forall |left:usize| #[trigger] remainder(t,(i+1) as usize,nt,total,rest,left)
        ==> remainder(s,i,nt,total,fuel,left),
{
    assert forall |end:usize,left:usize,err:&str|
        #[trigger] stops(t,(i+1) as usize,nt,total,rest,end,left,err)
        implies stops(s,i,nt,total,fuel,end,left,err) by {
        assert(exists |next:Scan,k:usize,v:Block,j:usize,r:usize| left<=r<=fuel
            && #[trigger] row(s,next,i,nt,total,k,v,j,fuel-r)
            && stops(next,(i+1) as usize,nt,total,r,end,left,err));
    }
    assert forall |left:usize| #[trigger] remainder(t,(i+1) as usize,nt,total,rest,left)
        implies remainder(s,i,nt,total,fuel,left) by {
        let charge=(fuel-left) as usize;
        let tail=(rest-left) as usize;
        assert(charge-tail==fuel-rest);
        assert(row(s,t,i,nt,total,n,u,used,charge-tail));
        assert(checks(t,(i+1) as usize,nt,total,tail));
        assert(exists |next:Scan,k:usize,v:Block,j:usize,r:usize|
            #[trigger] row(s,next,i,nt,total,k,v,j,charge-r) && checks(next,(i+1) as usize,nt,total,r));
    }
}
}

impl<'a, 't> Scan<'a, 't> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).defs.len()<=nt,old(self).proj.len()<=nt,
        ensures *final(fuel)<=*old(fuel),
            compact_scan(*old(self),i,nt) ==>
                *old(fuel)<=*final(fuel)+64*remaining_bytes(*old(self)),
            compact_scan(*old(self),i,nt) && r.is_ok() ==>
                compact_scan(*final(self),(i+1) as usize,nt)
                && *old(fuel)+64*remaining_bytes(*final(self))
                    <=*final(fuel)+64*remaining_bytes(*old(self)),
            machine::retained(*final(st))+*final(fuel)
                <=machine::retained(*old(st))+*old(fuel),
            // A declaration consumes its body even if a later check rejects it.
            // A header failure preserves the previous state and unread stream.
            machine::retained(*final(st))+final(self).file.proofs.0@.len()
                <=machine::retained(*old(st))+old(self).file.proofs.0@.len(),
            machine::slots(*old(st))<=crate::unify::CAP ==>
                machine::slots(*final(st))<=crate::unify::CAP+(if r.is_ok() {0int} else {63int}),
            machine::argument_space(*old(st)) ==> machine::argument_space(*final(st)),
            machine::bounded_args(*old(st)) ==> machine::bounded_args(*final(st)),
            final(self).defs.len()<=nt,final(self).proj.len()<=nt,
            // A malformed header may fail before reaching the first command.
            // Once the body was read, no previous theorem can supply its Ref.
            i>=nt && reader::declaration(proof_bytes(*old(self)),6)
              && machine::stale_ref(body(*old(self)),0) ==> r.is_err() && (
                if proof_bytes(*final(self))==proof_bytes(*old(self)) {
                    *final(fuel)==*old(fuel) && *final(st)==*old(st)
                } else {
                    machine::fresh(*final(st)) && machine::ref_failure(r,*old(fuel),*final(fuel))
                }),
            r.is_err() && i<total ==>
                stops(*old(self),i,nt,total,*old(fuel),i,*final(fuel),r.unwrap_err()),
            r.is_ok() ==> (forall |end:usize,left:usize,err:&str|
                #[trigger] stops(*final(self),(i+1) as usize,nt,total,*final(fuel),end,left,err)
                ==> stops(*old(self),i,nt,total,*old(fuel),end,left,err)),
            r.is_ok() ==> i<total &&
              (forall |left:usize| #[trigger] remainder(*final(self),(i+1) as usize,nt,total,*final(fuel),left)
                ==> remainder(*old(self),i,nt,total,*old(fuel),left)),
    ))]
    fn next(
        &mut self,
        st: &mut State,
        i: usize,
        nt: usize,
        total: usize,
        fuel: &mut usize,
        work: &mut [usize],
    ) -> Check<()> {
        let thm = i >= nt;
        let prior = if thm { nt } else { i };
        if nt < 3 || i >= total || self.defs.len() != prior || self.proj.len() != prior {
            return Err(CODE);
        }
        let block = if thm {
            self.file.theorems
        } else {
            self.file.terms
        };
        let (n, u) = header(block, i, thm)?;
        let stmt = self.file.proofs.statement(if thm { 6 } else { 5 })?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let s=*old(self);
            assert(ready(s,i,nt));
            assert(stmt.0@.len()+1<=reader::operand(proof_bytes(s)));
            assert(u.body.0@.len()<=part(s,thm).body.0@.len());
        }
        if !thm {
            self.proj.push(VAR);
        }
        let used = if i < 3 {
            if !stmt.0.is_empty() {
                return Err(CODE);
            }
            0
        } else {
            // Keep capacity across declarations. All proof-local references expire here.
            st.arena.clear();
            st.stack.clear();
            st.heap.clear();
            st.hyp = None;
            #[cfg(verus_keep_ghost)]
            proof! { assert(machine::fresh(*st)); }
            let mut indices = [0usize; 64];
            let mut j = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant j<=n<=64,
                decreases n-j,
            ))]
            while j < n {
                indices[j] = j;
                j += 1;
            }
            let (params, _) = indices.split_at(n);
            let binding = st.bind(
                stmt,
                u.body,
                &self.defs,
                thm,
                params,
                &mut self.proj,
                fuel,
                work,
            );
            #[cfg(verus_keep_ghost)]
            proof! {
                let s=*old(self);
                assert(stmt.0@==body(s));
                if binding.is_err() {
                    let err=binding.unwrap_err();
                    assert(charged(s,i,nt,n,u,*st,params@,*old(fuel),*fuel,err));
                    assert(stops(s,i,nt,total,*old(fuel),i,*fuel,err));
                } else {
                    let (e,len)=binding.unwrap();
                    assert(machine::bound(*st,body(s),u.body.0@,s.defs@,thm,params@,
                        slots(s.proj@,thm),self.proj@,e,len,*old(fuel)-*fuel));
                    assert forall |err:&str| #[trigger] stops(s,i,nt,total,*old(fuel),i,*fuel,err) by {
                        assert(charged(s,i,nt,n,u,*st,params@,*old(fuel),*fuel,err));
                    }
                }
            }
            let (e, len) = binding?;
            self.target.compare(i, thm, st, e, n, work)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                let s=*old(self);
                let p=s.proj@;
                assert(stmt.0@==body(s));
                assert(machine::bound(*st,body(s),u.body.0@,s.defs@,thm,params@,
                    slots(p,thm),self.proj@,e,len,*old(fuel)-*fuel));
                assert(evidence(s,i,thm,n,u,len,self.proj@,*old(fuel)-*fuel));
            }
            len
        };
        let updated = advance(u, used, i + 1 == total)?;
        if thm {
            self.file.theorems = updated;
        } else {
            let mut cursor = u.body;
            self.defs.push(Cursor(cursor.take(used)?));
            self.file.terms = updated;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ext_equal(self.defs@.take(old(self).defs@.len() as int),old(self).defs@));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if i<3 {
                assert(body(*old(self)).len()==0);
                assert(self.proj@==old(self).proj@.push(VAR));
            } else {
                assert(evidence(*old(self),i,thm,n,u,used,self.proj@,*old(fuel)-*fuel));
            }
            link(*old(self),*self,i,nt,total,n,u,used,*old(fuel),*fuel);
            if compact_scan(*old(self),i,nt) {
                compact_row(*old(self),*self,i,nt,total,n,u,used,*old(fuel)-*fuel);
            }
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> done(*self,nt),
    ))]
    fn finish(&self, nt: usize) -> Check<()> {
        let l = self.file;
        if !l.terms.dir.0.is_empty()
            || !l.terms.body.0.is_empty()
            || !l.theorems.dir.0.is_empty()
            || !l.theorems.body.0.is_empty()
            || self.defs.len() != nt
            || self.proj.len() != nt
            || l.proofs.0.len() != 5
        {
            return Err("trailing or missing MMB bytes");
        }
        zero(l.proofs.0)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires target.source.0.len()<=crate::TARGET_LIMIT,old(work).len()<=crate::unify::CAP,
    ensures r.is_ok() ==> accepted(bytes@,target) && expanded(target) && isolated(bytes@)
        && 48<=bytes.len() && target.bodies@.len()+3==target.names@.len()
        && target.bodies@.len()+target.rows@.len()<=proof_commands(bytes@)
        && proof_commands(bytes@)+2*target.bodies@.len()+65*target.rows@.len()<=64*bytes.len()
        && 3*target.bodies@.len() + 66*target.rows@.len() <= 64*bytes.len()
        && crate::text::fixed(target)
        && crate::text::unique_names(target.names@)
        && crate::text::unique_names(target.labels@),
))]
pub(crate) fn verify<'a>(bytes: &'a [u8], target: Expected, work: &mut [usize]) -> Check<()> {
    let nt = target.names.len();
    let nh = target.rows.len();
    if nt < 3 || target.bodies.len() != nt - 3 {
        return Err(crate::unify::MATCH);
    }
    let file = open(bytes, nt, nh)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        // Both directory slices and the sort commands precede the proof.
        assert(52+8*(nt+nh)<=bytes.len());
        assert(nt+nh<=4194297);
    }
    let defs = Vec::new();
    let mut order = target.check_source()?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(order.len()==nt+nh);
        assert(crate::text::declaration_space(target));
        scratch_limit(nt+nh);
    }
    // Reuse the checked permutation's allocation for the fresh projection table.
    order.clear();
    if nt > usize::MAX - nh {
        return Err(CODE);
    }
    let total = nt + nh;
    let mut fuel = bytes.len() * 64;
    let mut scan = Scan {
        target,
        file,
        defs,
        proj: order,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        start_scan(bytes@,target,scan,nt,nh,total);
        assert(remaining_bytes(scan)+52+8*total==bytes.len());
    }
    let mut st = State {
        arena: Vec::new(),
        stack: Vec::new(),
        heap: Vec::new(),
        hyp: None,
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=total,scan.defs.len()<=nt,scan.proj.len()<=nt,nt<=total<=798908,
            old(work).len()<=crate::unify::CAP,
            fuel<=64*bytes.len(),
            compact_input(bytes@,nt) ==> compact_scan(scan,i,nt)
                && 64*(remaining_bytes(scan)+52+8*total)<=fuel,
            machine::retained(st)+fuel<=64*bytes.len(),
            machine::retained(st)+scan.file.proofs.0@.len()<=file.proofs.0@.len()<=bytes.len(),
            machine::argument_space(st),
            machine::slots(st)<=crate::unify::CAP, machine::bounded_args(st),
            forall |end:usize,left:usize,err:&str| #[trigger] stops(scan,i,nt,total,fuel,end,left,err)
                ==> prefix_debit(bytes@,target,end,left,err),
            forall |left:usize| #[trigger] remainder(scan,i,nt,total,fuel,left)
                ==> settled(bytes@,target,left),
        decreases total-i,
    ))]
    while i < total {
        let outcome = scan.next(&mut st, i, nt, total, &mut fuel, work);
        #[cfg(verus_keep_ghost)]
        // Work borrows the caller's single allocation throughout the scan.
        proof! {scan_space(scan,st,total,old(work)@.len());}
        if let Err(err) = outcome {
            // Even a malformed declaration leaves the header, directories
            // and sort commands' share of the budget untouched.
            #[cfg(verus_keep_ghost)]
            proof! {
                prefix_account(bytes@,target,i,fuel,err);
                assert(compact_input(bytes@,nt) ==> 64*(52+8*total)<=fuel);
            }
            return Err(err);
        }
        i += 1;
    }
    if let Err(err) = scan.finish(nt) {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(stops(scan,i,nt,total,fuel,i,fuel,err));
            prefix_account(bytes@,target,i,fuel,err);
        }
        return Err(err);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(remainder(scan,i,nt,total,fuel,fuel));
        assert(settled(bytes@,target,fuel));
        assert(accepted(bytes@,target));
        sound(bytes@,target);
    }
    Ok(())
}
