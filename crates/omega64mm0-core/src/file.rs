//! Stripped MM0B layout. Each directory, data section and proof stream is
//! consumed exactly once and in order.
extern crate alloc;
use crate::conversion::{self, VAR};
#[cfg(verus_keep_ghost)]
use crate::conversion::{App, Definition};
use crate::machine::{ArgumentStorage, State};
use crate::reader::{Cursor, BOUNDS, CODE};
use crate::text::Expected;
#[cfg(verus_keep_ghost)]
use crate::{derivation, machine, reader};
use crate::{input, Goal, Node};
use alloc::string::String;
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

// The host supplies storage only. All proof and text decisions are made here.
pub trait Host: ArgumentStorage {
    fn state(&self, stmt: Cursor) -> State;
}

/// The renderer supplies candidate views, never the graph or the goals.
pub struct Tables<'a> {
    pub source: Cursor<'a>,
    pub names: Vec<Cursor<'a>>,
    pub bodies: Vec<Cursor<'a>>,
    pub rows: Vec<Cursor<'a>>,
    pub aux: &'a [crate::text::Aux],
    pub hyp: Cursor<'a>,
    pub order: Vec<usize>,
}

pub trait Renderer: Host + Sized {
    fn render(graph: &[Node], goals: &[Goal]) -> Result<Self, String>;
    fn tables(&self) -> Tables<'_>;
}

#[derive(Debug)]
pub enum Reject {
    Source(input::Error),
    Goal(input::Error),
    Render(String),
    Check(&'static str),
}

struct Scan<'a, 't> {
    target: Expected<'t>,
    file: Layout<'a>,
    defs: Vec<Cursor<'a>>,
    proj: Vec<usize>,
}

#[cfg(verus_keep_ghost)]
verus! {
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

spec fn evidence(s:Scan,i:usize,thm:bool,n:usize,u:Block,used:usize,out:Seq<usize>)->bool {
    exists |st:State,e:usize,params:Seq<usize>|
        params.len()==n && #[trigger] machine::bound(st,body(s),u.body.0@,s.defs@,thm,
            params,slots(s.proj@,thm),out,e,used)
            && crate::text::corresponds(s.target,i,thm,st,e,n)
}

spec fn row(s:Scan,t:Scan,i:usize,nt:usize,total:usize,n:usize,u:Block,used:usize)->bool {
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
        used==0 && body(s).len()==0 && t.proj@==p.push(VAR)
    } else {
        evidence(s,i,thm,n,u,used,t.proj@)
    }
}

spec fn done(s:Scan,nt:usize)->bool {
    &&& s.file.terms.dir.0@.len()==0 && s.file.terms.body.0@.len()==0
    &&& s.file.theorems.dir.0@.len()==0 && s.file.theorems.body.0@.len()==0
    &&& s.defs@.len()==nt && s.proj@.len()==nt
    &&& proof_bytes(s).len()==5 && zeros(proof_bytes(s))
}
spec fn checks(s:Scan,i:usize,nt:usize,total:usize)->bool
    decreases total-i,
{
    if i>=total {i==total && done(s,nt)}
    else {exists |t:Scan,n:usize,u:Block,used:usize|
        #[trigger] row(s,t,i,nt,total,n,u,used) && checks(t,(i+1) as usize,nt,total)}
}
pub closed spec fn accepted(b:Seq<u8>,target:Expected)->bool {
    let nt=target.names@.len() as usize;
    let nh=target.rows@.len() as usize;
    &&& crate::text::source(target)
    &&& target.bodies@.len()+3==nt
    &&& nt+nh<=usize::MAX
    &&& exists |s:Scan| s.target==target && layout(b,nt,nh,s.file) && s.defs@.len()==0 && s.proj@.len()==0
        && #[trigger] checks(s,0,nt,(nt+nh) as usize)
}

proof fn start_scan(b:Seq<u8>,target:Expected,scan:Scan,nt:usize,nh:usize,total:usize)
    requires scan.target==target, layout(b,nt,nh,scan.file),
        scan.defs@.len()==0, scan.proj@.len()==0, crate::text::source(target),
        nt==target.names@.len(), nh==target.rows@.len(),
        target.bodies@.len()+3==nt, nt+nh==total,
    ensures checks(scan,0,nt,total) ==> accepted(b,target),
{
    if checks(scan,0,nt,total) {
        assert(nt+nh<=usize::MAX);
        assert((target.names@.len() as usize)==nt && (target.rows@.len() as usize)==nh);
        assert((nt+nh) as usize==total);
        assert(exists |s:Scan| s.target==target && layout(b,nt,nh,s.file)
            && s.defs@.len()==0 && s.proj@.len()==0 && #[trigger] checks(s,0,nt,total));
        assert(accepted(b,target));
    }
}

// File-level meaning without cached projections or a board hypothesis.
spec fn definition_at(t:Expected,d:Seq<Definition>,k:int)->bool {
    let b=d[k];
    let index=conversion::expand(d.take(k),b.arena,b.vars,b.root as int);
    &&& 0<=k<t.bodies@.len()
    &&& b.vars==machine::arity((k+3) as usize)
    &&& machine::formed(b.arena,k+3,b.vars as int)
    &&& crate::text::spells(b.arena,t.names@,b.vars,t.bodies@[k].0@,seq![b.root])
    &&& index.is_some() && index.unwrap()<b.vars
}

spec fn library(t:Expected,d:Seq<Definition>)->bool {
    forall |k:int| 0<=k<d.len() ==> #[trigger] definition_at(t,d,k)
}

// Both boards use the same checked applications. The hypothesis must
// contain literal ok constants, even if other terms also reduce to ok.
spec fn conclusion_at(t:Expected,d:Seq<Definition>,k:int,a:Seq<App>,h:usize,e:usize)->bool {
    &&& 0<=k<t.rows@.len()
    &&& machine::formed(a,t.names@.len() as int,0)
    &&& crate::text::spells(a,t.names@,0,t.hyp.0@,seq![h])
    &&& crate::text::spells(a,t.names@,0,t.rows@[k].0@,seq![e])
    &&& crate::witness::wired(t,k,a,e as int)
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

spec fn conclusion(t:Expected,d:Seq<Definition>,k:int)->bool {
    exists |a:Seq<App>,h:usize,e:usize| #[trigger] conclusion_at(t,d,k,a,h,e)
}

spec fn complete_library(t:Expected,d:Seq<Definition>)->bool {
    &&& d.len()+3==t.names@.len() && d.len()==t.bodies@.len()
    &&& library(t,d)
    &&& forall |k:int| 0<=k<t.rows@.len() ==> #[trigger] conclusion(t,d,k)
}

#[verifier::opaque]
pub closed spec fn expanded(t:Expected)->bool {
    exists |d:Seq<Definition>| #[trigger] complete_library(t,d)
}

proof fn extend_library(t:Expected,d:Seq<Definition>,b:Definition)
    requires library(t,d), d.len()<t.bodies@.len(),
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

proof fn expand_theorems(s:Scan,i:usize,nt:usize,total:usize,d:Seq<Definition>)
    requires checks(s,i,nt,total),crate::text::source(s.target),
        nt<=i<=total,nt==s.target.names@.len(),
        d.len()+3==nt,conversion::agrees(d,s.proj@),
    ensures forall |k:int| i-nt<=k<total-nt ==> #[trigger] conclusion(s.target,d,k),
    decreases total-i,
{
    if i<total {
        let (t,n,u,used)=choose |t:Scan,n:usize,u:Block,used:usize|
            #[trigger] row(s,t,i,nt,total,n,u,used) && checks(t,(i+1) as usize,nt,total);
        assert(evidence(s,i,true,n,u,used,t.proj@));
        let (st,e,params)=choose |st:State,e:usize,params:Seq<usize>|
            params.len()==n && #[trigger] machine::bound(st,body(s),u.body.0@,s.defs@,true,
                params,slots(s.proj@,true),t.proj@,e,used)
                && crate::text::corresponds(s.target,i,true,st,e,n);
        machine::checked_shape(body(s),true,s.defs@,st,e);
        crate::text::result_spelling(s.target,i,true,st,e,n);
        crate::text::premise_shape(s.target,i,st,e);
        let h=st.hyp.unwrap();
        let a=st.arena@;
        board_values(a,d,s.proj@,e,h);
        assert(conclusion_at(s.target,d,i-nt,a,h,e));
        assert(conclusion(s.target,d,i-nt));
        expand_theorems(t,(i+1) as usize,nt,total,d);
    }
}

proof fn expand_definitions(s:Scan,i:usize,nt:usize,total:usize,d:Seq<Definition>)
    requires checks(s,i,nt,total),crate::text::source(s.target),
        i<=nt,nt>=3,nt==s.target.names@.len(),
        nt==s.target.bodies@.len()+3,total==nt+s.target.rows@.len(),
        s.proj@.len()==i, d.len()==if i<3 {0int} else {i-3},
        conversion::agrees(d,s.proj@), library(s.target,d),
    ensures expanded(s.target),
    decreases nt-i,
{
    if i==nt {
        expand_theorems(s,nt,nt,total,d);
        reveal(expanded);
        assert(complete_library(s.target,d));
        return;
    }
    let (t,n,u,used)=choose |t:Scan,n:usize,u:Block,used:usize|
        #[trigger] row(s,t,i,nt,total,n,u,used) && checks(t,(i+1) as usize,nt,total);
    if i<3 {
        expand_definitions(t,(i+1) as usize,nt,total,d);
    } else {
        assert(evidence(s,i,false,n,u,used,t.proj@));
        let (st,e,params)=choose |st:State,e:usize,params:Seq<usize>|
            params.len()==n && #[trigger] machine::bound(st,body(s),u.body.0@,s.defs@,false,
                params,slots(s.proj@,false),t.proj@,e,used)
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
        extend_library(s.target,d,b);
        expand_definitions(t,(i+1) as usize,nt,total,d.push(b));
    }
}

// Follow the actual declaration stream to the theorem for source row i.
proof fn output(s:Scan,j:usize,nt:usize,total:usize,i:usize)
    requires checks(s,j,nt,total), crate::text::source(s.target),
        i<s.target.graph@.len(), nt==s.target.names@.len(), nt>=3,
        j<=nt+s.target.aux@.len()+i<total,
    ensures crate::witness::judgment(s.target,i as int),
    decreases total-j,
{
    let (t,n,u,used)=choose |t:Scan,n:usize,u:Block,used:usize|
        #[trigger] row(s,t,j,nt,total,n,u,used) && checks(t,(j+1) as usize,nt,total);
    if j<nt+s.target.aux@.len()+i {
        output(t,(j+1) as usize,nt,total,i);
    } else {
        assert(evidence(s,j,true,n,u,used,t.proj@));
        let (st,e,params)=choose |st:State,e:usize,params:Seq<usize>|
            params.len()==n && #[trigger] machine::bound(st,body(s),u.body.0@,s.defs@,true,
                params,slots(s.proj@,true),t.proj@,e,used)
                && crate::text::corresponds(s.target,j,true,st,e,n);
        crate::text::output_meaning(s.target,i,j,st,e,n);
    }
}

pub open spec fn judgments(t:Expected)->bool {
    forall |i:usize| i<t.graph@.len() ==> #[trigger] crate::witness::judgment(t,i as int)
}

proof fn sound(b:Seq<u8>,target:Expected)
    requires accepted(b,target),
    ensures expanded(target), judgments(target), crate::derivation::boards(target.graph@,target.goals@),
        crate::derivation::established(target.graph@,target.goals@),
{
    let nt=target.names@.len() as usize;
    let nh=target.rows@.len() as usize;
    assert(target.names.len()==nt && target.rows.len()==nh);
    let s=choose |s:Scan| s.target==target && layout(b,nt,nh,s.file)
        && s.defs@.len()==0 && s.proj@.len()==0 && #[trigger] checks(s,0,nt,(nt+nh) as usize);
    expand_definitions(s,0,nt,(nt+nh) as usize,Seq::empty());
    assert forall |i:usize| i<target.graph@.len() implies
        #[trigger] crate::witness::judgment(target,i as int) by {
        crate::text::output_index(target,i);
        output(s,0,nt,(nt+nh) as usize,i);
    }
    crate::text::nonempty(target);
    assert(crate::witness::judgment(target,0));
    assert(target.graph.len()==target.graph@.len());
    assert forall |j:int| 0<=j<target.graph@.len() implies ({
        let n=#[trigger] target.graph@[j];
        &&& n.op==target.goals@[j].op && crate::derivation::inputs(target.goals@,j,n)
            && crate::derivation::arity(target.goals@[j],n.refs)
        &&& crate::derivation::meaning(target.goals@[j])
    }) by {
        assert(crate::witness::judgment(target,(j as usize) as int));
    }
}

proof fn link(s:Scan,t:Scan,i:usize,nt:usize,total:usize,n:usize,u:Block,used:usize)
    requires row(s,t,i,nt,total,n,u,used),
    ensures checks(t,(i+1) as usize,nt,total) ==> checks(s,i,nt,total),
{
    if checks(t,(i+1) as usize,nt,total) {
        assert(exists |next:Scan,k:usize,v:Block,j:usize|
            #[trigger] row(s,next,i,nt,total,k,v,j) && checks(next,(i+1) as usize,nt,total));
    }
}
}

impl<'a, 't> Scan<'a, 't> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures *final(fuel)<=*old(fuel),
            r.is_ok() ==> i<total &&
              (checks(*final(self),(i+1) as usize,nt,total) ==> checks(*old(self),i,nt,total)),
    ))]
    fn next<H: Host>(
        &mut self,
        i: usize,
        nt: usize,
        total: usize,
        host: &H,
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
        if !thm {
            self.proj.push(VAR);
        }
        let used = if i < 3 {
            if !stmt.0.is_empty() {
                return Err(CODE);
            }
            0
        } else {
            let mut st = host.state(stmt);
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
            let (e, len) = st.bind(
                stmt,
                u.body,
                &self.defs,
                thm,
                params,
                &mut self.proj,
                fuel,
                work,
                host,
            )?;
            self.target.compare(i, thm, &st, e, n, work)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                let s=*old(self);
                let p=s.proj@;
                assert(stmt.0@==body(s));
                assert(machine::bound(st,body(s),u.body.0@,s.defs@,thm,params@,
                    slots(p,thm),self.proj@,e,len));
                assert(evidence(s,i,thm,n,u,len,self.proj@));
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
                assert(evidence(*old(self),i,thm,n,u,used,self.proj@));
            }
            link(*old(self),*self,i,nt,total,n,u,used);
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

/// The order buffer initially holds term IDs sorted by name. It is checked
/// before this function clears it and uses it for definition projections.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> accepted(bytes@,target) && judgments(target) && expanded(target)
        && crate::text::fixed(target)
        && crate::board::generated(target)
        && crate::text::unique_names(target.names@)
        && crate::derivation::boards(target.graph@,target.goals@)
        && crate::derivation::established(target.graph@,target.goals@),
))]
pub fn verify<'a, H: Host>(
    bytes: &'a [u8],
    target: Expected,
    host: &H,
    defs: Vec<Cursor<'a>>,
    mut order: Vec<usize>,
    work: &mut [usize],
) -> Check<()> {
    let nt = target.names.len();
    let nh = target.rows.len();
    if nt < 3 || target.bodies.len() != nt - 3 {
        return Err(crate::unify::MATCH);
    }
    let file = open(bytes, nt, nh)?;
    target.check_source(&order)?;
    // Reuse the checked permutation's allocation for the fresh projection table.
    order.clear();
    if !defs.is_empty() || nt > usize::MAX - nh {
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
    proof! {start_scan(bytes@,target,scan,nt,nh,total);}
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=total, checks(scan,i,nt,total) ==> accepted(bytes@,target),
        decreases total-i,
    ))]
    while i < total {
        scan.next(i, nt, total, host, &mut fuel, work)?;
        i += 1;
    }
    scan.finish(nt)?;
    #[cfg(verus_keep_ghost)]
    proof! {sound(bytes@,target);}
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn verified(t:Expected,spec:Seq<u8>,proof:Seq<u8>,counts:(usize,usize))->bool {
    &&& t.source.0@==spec && spec.len()<=16777216 && proof.len()<=33554432
    &&& t.rows@.len()==counts.0 && t.graph@.len()==counts.1
    &&& 0<counts.1==t.goals@.len()<=4096 && counts.0==counts.1+t.aux@.len()
    &&& accepted(proof,t) && judgments(t) && expanded(t)
    &&& crate::text::fixed(t) && crate::board::generated(t)
    &&& crate::text::unique_names(t.names@)
    &&& crate::derivation::boards(t.graph@,t.goals@)
    &&& crate::derivation::established(t.graph@,t.goals@)
}

pub closed spec fn rendered(graph:Seq<Node>,goals:Seq<Goal>,spec:Seq<u8>,proof:Seq<u8>,counts:(usize,usize))->bool {
    exists |t:Expected| #[trigger] verified(t,spec,proof,counts)
        && t.graph@==graph && t.goals@==goals
}

pub closed spec fn request(src:Seq<u8>,goal:Seq<u8>,spec:Seq<u8>,proof:Seq<u8>,counts:(usize,usize))->bool {
    exists |t:Expected| #[trigger] verified(t,spec,proof,counts)
        && input::source(src,t.graph@) && input::target(goal,t.goals@)
}

// The caller may parse independently. Neither the renderer's tables nor
// the existential witness inside request need to be supplied by the caller.
pub proof fn request_rows(src:Seq<u8>,goal:Seq<u8>,spec:Seq<u8>,proof:Seq<u8>,
    counts:(usize,usize),p:Seq<Node>,d:Seq<Goal>)
    requires request(src,goal,spec,proof,counts),input::source(src,p),input::target(goal,d),
    ensures rendered(p,d,spec,proof,counts),derivation::established(p,d),
        derivation::boards(p,d),p.len()==d.len()==counts.1,counts.1<=counts.0,
{
    let t=choose |t:Expected| #[trigger] verified(t,spec,proof,counts)
        && input::source(src,t.graph@) && input::target(goal,t.goals@);
    input::unique(src,goal,p,d,t.graph@,t.goals@);
}

// Each implication is independent. Only the source wiring selects a route.
pub proof fn section_38_25(src:Seq<u8>,goal:Seq<u8>,spec:Seq<u8>,proof:Seq<u8>,
    counts:(usize,usize),p:Seq<Node>,d:Seq<Goal>,k:int,j:int,w:u64)
    requires request(src,goal,spec,proof,counts),input::source(src,p),input::target(goal,d),
    ensures
        derivation::interleaved_graph(p,k) ==> ({
            &&& d[k+10].out==1u64<<42
            &&& w<64 ==> (derivation::member(d,k+10,w)==(w%4==2 && w/4%4==2 && w/16==2))
            &&& w<64 ==> (derivation::member(d,k+10,w)==(w==42))
        }),
        derivation::complement_graph(p,k) ==> ({
            &&& d[k+12].out==((1u64<<21)|(1u64<<42))
            &&& w<64 ==> (derivation::member(d,k+10,w)==(w/8+w%8==7))
            &&& w<64 ==> (derivation::member(d,k+12,w)==(w/8+w%8==7 && w & (w>>1)==0))
            &&& w<64 ==> (derivation::member(d,k+12,w)==(w==21 || w==42))
        }),
        derivation::directed_graph(p,k,j) ==> ({
            let forward=p[j].y==32;
            &&& d[j+1].out==(if forward {1u64<<42} else {1u64<<21})
            &&& w<64 ==> (derivation::member(d,j+1,w)==(w/8+w%8==7 && w & (w>>1)==0
                && (if forward {w/8>w%8} else {w/8<w%8})))
            &&& w<64 ==> (derivation::member(d,j+1,w)==(if forward {w==42} else {w==21}))
        }),
        derivation::shifted_graph(p,k) ==> d[k+6].out==1 &&
            d[k+5].out==(if p[k+1].x==42 {1u64<<42} else {(1u64<<40)|(1u64<<42)}),
{
    request_rows(src,goal,spec,proof,counts,p,d);
    if derivation::interleaved_graph(p,k) {
        derivation::interleaved_mask(p,d,k);
        if w<64 {derivation::interleaved_rows(p,d,k,w);}
    }
    if derivation::complement_graph(p,k) {
        derivation::complement_mask(p,d,k);
        if w<64 {derivation::complement_rows(p,d,k,w);}
    }
    if derivation::directed_graph(p,k,j) {
        derivation::directed_mask(p,d,k,j);
        if w<64 {derivation::directed_rows(p,d,k,j,w);}
    }
    if derivation::shifted_graph(p,k) {derivation::shifted_counterexample(p,d,k);}
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> rendered(graph@,goals@,spec@,bytes@,r.unwrap()),
))]
pub fn verify_rendered<H: Renderer>(
    graph: &[Node],
    goals: &[Goal],
    spec: &[u8],
    bytes: &[u8],
    host: &H,
    work: &mut [usize],
) -> Check<(usize, usize)> {
    if spec.len() > 16777216 || bytes.len() > 33554432 {
        return Err("resource limit: selector file");
    }
    let tables = host.tables();
    let mut submitted = Cursor(spec);
    if spec.len() != tables.source.0.len()
        || crate::text::eat(&mut submitted, tables.source.0).is_err()
    {
        return Err("selector MM0 mismatch");
    }
    let t = Expected {
        source: Cursor(spec),
        names: &tables.names,
        bodies: &tables.bodies,
        rows: &tables.rows,
        graph,
        goals,
        aux: tables.aux,
        hyp: tables.hyp,
    };
    let defs = Vec::with_capacity(tables.names.len());
    verify(bytes, t, host, defs, tables.order, work)?;
    let counts = (tables.rows.len(), graph.len());
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(spec@,tables.source.0@));
        crate::text::nonempty(t);
        crate::board::counts(t);
        assert(verified(t,spec@,bytes@,counts));
        assert(rendered(graph@,goals@,spec@,bytes@,counts));
    }
    Ok(counts)
}

/// Check all four caller buffers in a single invocation. Reconstruct only
/// after parsing. Use the submitted specification for the proof scan.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> request(src@,goal@,spec@,bytes@,r.unwrap()),
))]
pub fn verify_request<H: Renderer>(
    src: &[u8],
    goal: &[u8],
    spec: &[u8],
    bytes: &[u8],
    work: &mut [usize],
) -> Result<(usize, usize), Reject> {
    let graph = match input::program(src) {
        Ok(g) => g,
        Err(e) => return Err(Reject::Source(e)),
    };
    let goals = match input::goals(goal) {
        Ok(g) => g,
        Err(e) => return Err(Reject::Goal(e)),
    };
    let host = match H::render(&graph, &goals) {
        Ok(h) => h,
        Err(e) => return Err(Reject::Render(e)),
    };
    match verify_rendered(&graph, &goals, spec, bytes, &host, work) {
        Ok(counts) => Ok(counts),
        Err(e) => Err(Reject::Check(e)),
    }
}
