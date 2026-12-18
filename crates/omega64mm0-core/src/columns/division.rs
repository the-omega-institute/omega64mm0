//! Two checked boards for a restoring division. The receiver supplies the
//! original request and wiring. The quotient and bounds are conclusions.
use super::*;
use crate::text::{clean_names, spells, read_application, read_leaf};
use crate::machine::formed;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;

verus! {

pub struct Run {
    pub n:u64,
    pub y:u64,
    pub q:u64,
    pub r:Seq<u64>,
    pub sub:Seq<Word>,
}

pub open spec fn step(w:Run,i:int)->bool {
    let t=w.sub[i];
    &&& links(t) && t.sub && t.right==w.y
    &&& t.left==(2*w.r[i+1]+digit(w.n as int,i))%18446744073709551616int
    &&& digit(w.q as int,i)==1-t.flags[64]
    &&& w.r[i]==if t.flags[64]==1 {t.left} else {t.value}
}

pub open spec fn run(w:Run)->bool {
    &&& w.y>0 && w.r.len()==65 && w.r[64]==0 && w.sub.len()==64
    &&& forall |i:int| 0<=i<64 ==> #[trigger] step(w,i)
}

pub open spec fn valid_word(t:Word)->bool {
    forall |j:int| 0<=j<64 ==> #[trigger] equation(t,j)
}

proof fn exact_word(t:Word)
    requires links(t),valid_word(t),
    ensures result(t),
{
    telescope(t,0);
    radix64();
    assert(t.flags[64]==0 || t.flags[64]==1);
}

pub open spec fn prefix(w:Run,i:int)->bool {
    &&& high(w.n as int,i)==high(w.q as int,i)*(w.y as int)+w.r[i]
    &&& w.r[i]<w.y
    &&& w.r[i]<=high(w.n as int,i)
}

proof fn bounded_prefix(n:u64,i:int)
    requires 0<=i<=64,
    ensures 0<=high(n as int,i)<=n,
    decreases i,
{
    if i>0 {bounded_prefix(n,i-1);}
}

proof fn restore(w:Run,i:int)
    requires run(w),0<=i<64,valid_word(w.sub[i]),prefix(w,i+1),
    ensures prefix(w,i),w.sub[i].left==2*w.r[i+1]+digit(w.n as int,i),
{
    let t=w.sub[i];
    let a=high(w.n as int,i);
    let b=high(w.q as int,i);
    let num=high(w.n as int,i+1);
    let q=high(w.q as int,i+1);
    let y=w.y as int;
    let c=digit(w.n as int,i);
    assert(step(w,i));
    exact_word(t);
    assert(a==2*num+c && b==2*q+1-t.flags[64]);
    bounded_prefix(w.n,i);
    assert(2*w.r[i+1]+c<=a);
    assert(t.left==2*w.r[i+1]+c);
    assert(t.left<2*y);
    assert(a==2*(q*y)+t.left);
    if t.flags[64]==1 {
        assert(t.left<y && w.r[i]==t.left);
        assert(b*y==2*(q*y)) by(nonlinear_arith) requires b==2*q;
    } else {
        assert(t.flags[64]==0 && t.left==w.r[i]+y);
        assert(b*y==2*(q*y)+y) by(nonlinear_arith) requires b==2*q+1;
    }
}

proof fn restore_all(w:Run,i:int)
    requires run(w),0<=i<=64,
        forall |j:int| 0<=j<64 ==> #[trigger] valid_word(w.sub[j]),
    ensures prefix(w,i),
        forall |j:int| i<=j<64 ==> (#[trigger] w.sub[j]).left==2*w.r[j+1]+digit(w.n as int,j),
    decreases 64-i,
{
    if i==64 {
        bound(w.n,64);
        bound(w.q,64);
        assert(high(w.q as int,64)==0 && high(w.n as int,64)==0);
    } else {
        restore_all(w,i+1);
        restore(w,i);
    }
}

pub proof fn ordinary(w:Run)
    requires run(w),forall |j:int| 0<=j<64 ==> #[trigger] valid_word(w.sub[j]),
    ensures w.n==(w.q as int)*(w.y as int)+w.r[0],w.r[0]<w.y,
        w.q==(w.n as int)/(w.y as int),w.r[0]==(w.n as int)%(w.y as int),
        forall |j:int| 0<=j<64 ==> (#[trigger] w.sub[j]).left==2*w.r[j+1]+digit(w.n as int,j),
{
    restore_all(w,0);
    lemma_fundamental_div_mod_converse(w.n as int,w.y as int,w.q as int,w.r[0] as int);
}

pub proof fn positive(w:Run,before:Word,after:Word)
    requires run(w),forall |j:int| 0<=j<64 ==> #[trigger] valid_word(w.sub[j]),
        links(before),before.sub,before.left>0,before.right==1,
        valid_word(before),before.value==w.n,
        links(after),!after.sub,after.left==w.r[0],after.right==1,valid_word(after),
    ensures before.left==(w.q as int)*(w.y as int)+after.value,1<=after.value<=w.y,
        w.q==((before.left as int)-1)/(w.y as int),
        after.value==((before.left as int)-1)%(w.y as int)+1,
        before.flags[64]==0,after.flags[64]==0,
{
    exact_word(before);
    ordinary(w);
    exact_word(after);
    assert(before.flags[64]==0 && after.flags[64]==0);
}

// Embed a table entry at bit 1 to allow either incoming carry or borrow.
pub open spec fn local(j:int,p:int)->Word {
    Word{left:(2*(j/4%2)) as u64,right:(2*(j/2%2)) as u64,sub:j>=8,
        value:(2*(p/2)) as u64,
        flags:Seq::new(65,|i:int| if i==1 {j%2} else if i==2 {p%2} else {0int})}
}

pub open spec fn shape(s:Seq<int>)->bool {
    &&& s.len()==20
    &&& forall |j:int| 0<=j<20 ==> -1<= #[trigger] s[j] < (if j<16 {4int} else {2int})
}

pub open spec fn entries(t:Expected,s:Seq<int>,j:int)->Seq<u8>
    decreases 64-j,
{
    if j>=64 {seq![41u8]} else {
        let tail=entries(t,s,j+1);
        if j>=20 || s[j]<0 {t.names@[0].0@+seq![32u8]+tail}
        else if j<16 {call_text(t,113+j,args_text(t,local(j,s[j]),1,0,tail))}
        else {call_text(t,9+j-16,logic_args(t,s[j],tail))}
    }
}

spec fn correct(s:Seq<int>,j:int)->bool {
    let p=s[j];
    p<0 || (if j<16 {
        j/4%2+signed(j>=8,j/2%2+j%2)==p/2+signed(j>=8,2*(p%2))
    } else {p==if j==16 {0int} else {1int}})
}

proof fn arithmetic(t:Expected,d:Seq<Definition>,a:Seq<App>,r:usize,rest:Seq<usize>,
    j:int,p:int,tail:Seq<u8>)
    requires tables(d),clean_names(t.names@),t.names@.len()>=129,
        formed(a,t.names@.len() as int,0),a.len()<=usize::MAX,
        0<=j<16,0<=p<4,r<a.len(),rest.len()>0,expand(d,a,0,r as int)==Some(0usize),
        spells(a,t.names@,0,call_text(t,113+j,args_text(t,local(j,p),1,0,tail)),seq![r]+rest),
    ensures spells(a,t.names@,0,tail,rest),
        j/4%2+signed(j>=8,j/2%2+j%2)==p/2+signed(j>=8,2*(p%2)),
{
    let w=local(j,p);
    reveal_with_fuel(high,2);
    assert(links(w));
    assert(outputs(w,1)==p);
    assert(pair_id(inputs(w,1),w.sub)==113+j);
    crate::conversion::formal_marker();
    read_application(a,t.names@,0,r,rest,113+j,args_text(t,w,1,0,tail));
    let args=a[r as int].args@;
    assert(args.len()==4);
    read_args(t,w,1,a,args,rest,0,tail,r as int);
    assert(cell(a,r as int,w,1));
    cell_iff(d,a,r as int,w,1);
}

proof fn union_bit(t:Expected,d:Seq<Definition>,mmb:Seq<u8>,a:Seq<App>,r:usize,rest:Seq<usize>,
    j:int,p:int,tail:Seq<u8>)
    requires crate::reference::established(crate::GENESIS@),crate::text::canonical_text(t),
        crate::file::accepted(mmb,t),complete_library(t,d),
        tables(d),clean_names(t.names@),t.names@.len()>=129,
        formed(a,t.names@.len() as int,0),a.len()<=usize::MAX,
        16<=j<20,0<=p<2,r<a.len(),rest.len()>0,expand(d,a,0,r as int)==Some(0usize),
        spells(a,t.names@,0,call_text(t,9+j-16,logic_args(t,p,tail)),seq![r]+rest),
    ensures spells(a,t.names@,0,tail,rest),p==if j==16 {0int} else {1int},
{
    let id=9+j-16;
    let x=((j-16)/2) as u64;
    let y=(j%2) as u64;
    assert(x<=1 && y<=1);
    assert((x>>0usize)&1==x && (y>>0usize)&1==y
        && ((x|y)>>0usize)&1==(if x==0 && y==0 {0u64}else{1u64}))
        by(bit_vector) requires x<=1,y<=1;
    assert(logic_id(9,x,y,0)==id);
    logic_entry(t,mmb,d,9,x,y,0);
    assert(crate::file::definition_at(t,d,id-3));
    crate::conversion::formal_marker();
    read_application(a,t.names@,0,r,rest,id,logic_args(t,p,tail));
    logic_leaves(t,p,a,r,rest,tail);
    logic_selected(d,a,r,id,p,if j==16 {0int} else {1int});
}

proof fn scan(t:Expected,d:Seq<Definition>,mmb:Seq<u8>,a:Seq<App>,xs:Seq<usize>,
    s:Seq<int>,j:int)
    requires crate::reference::established(crate::GENESIS@),crate::text::canonical_text(t),
        crate::file::accepted(mmb,t),complete_library(t,d),
        tables(d),clean_names(t.names@),t.names@.len()>=129,
        formed(a,t.names@.len() as int,0),a.len()<=usize::MAX,
        shape(s),0<=j<=64,xs.len()+j==64,
        forall |p:int| 0<=p<xs.len() ==> #[trigger] xs[p]<a.len() && expand(d,a,0,xs[p] as int)==Some(0usize),
        spells(a,t.names@,0,entries(t,s,j),xs+seq![VAR]),
    ensures forall |p:int| j<=p<20 ==> #[trigger] correct(s,p),
    decreases 64-j,
{
    if j<64 {
        crate::conversion::formal_marker();
        let rest=xs.skip(1)+seq![VAR];
        let tail=entries(t,s,j+1);
        assert(ext_equal(seq![xs[0]]+rest,xs+seq![VAR]));
        if j>=20 || s[j]<0 {
            read_leaf(a,t.names@,xs[0],rest,0,tail);
        } else if j<16 {
            arithmetic(t,d,a,xs[0],rest,j,s[j],tail);
        } else {
            union_bit(t,d,mmb,a,xs[0],rest,j,s[j],tail);
        }
        assert forall |p:int| 0<=p<xs.skip(1).len() implies
            #[trigger] xs.skip(1)[p]<a.len() && expand(d,a,0,xs.skip(1)[p] as int)==Some(0usize) by {
            assert(xs.skip(1)[p]==xs[p+1]);
        }
        scan(t,d,mmb,a,xs.skip(1),s,j+1);
        assert(j<20 ==> correct(s,j));
    }
}

proof fn same_entries(t:Expected,u:Expected,s:Seq<int>,j:int)
    requires same_names(t,u),t.names@.len()>=129,shape(s),0<=j<=64,
    ensures entries(t,s,j)==entries(u,s,j),
    decreases 64-j,
{
    if j<64 {
        same_entries(t,u,s,j+1);
        if j>=20 || s[j]<0 {
            assert(t.names@[0].0@==u.names@[0].0@);
        } else if j<16 {
            same_args(t,u,local(j,s[j]),1,0,entries(u,s,j+1));
            assert(t.names@[113+j].0@==u.names@[113+j].0@);
        } else {
            assert(t.names@[9+j-16].0@==u.names@[9+j-16].0@);
            assert(t.names@[s[j]].0@==u.names@[s[j]].0@);
            assert(t.names@[1-s[j]].0@==u.names@[1-s[j]].0@);
        }
    }
}

pub open spec fn sound(t:Expected,k:int,s:Seq<int>)->bool {
    &&& shape(s) && 0<=k<t.rows@.len()
    &&& t.rows@[k].0@==call_text(t,2,entries(t,s,0))
}

proof fn from_sound(t:Expected,d:Seq<Definition>,mmb:Seq<u8>,u:Expected,k:int,s:Seq<int>)
    requires crate::reference::established(crate::GENESIS@),crate::text::canonical_text(t),
        crate::file::accepted(mmb,t),complete_library(t,d),
        tables(d),clean_names(t.names@),t.names@.len()>=129,
        crate::text::canonical_text(u),t.source.0@==u.source.0@,sound(u,k,s),
    ensures forall |j:int| 0<=j<20 ==> #[trigger] correct(s,j),
{
    crate::text::same_text(t,u);
    same_entries(t,u,s,0);
    assert(t.names@[2].0@==u.names@[2].0@);
    assert(sound(t,k,s));
    assert(crate::file::conclusion(t,d,k));
    let (a,h,e)=choose |a:Seq<App>,h:usize,e:usize| #[trigger] conclusion_at(t,d,k,a,h,e);
    crate::conversion::formal_marker();
    let xs=a[e as int].args@;
    assert(ext_equal(seq![e]+seq![],seq![e]));
    read_application(a,t.names@,0,e,seq![],2,entries(t,s,0));
    assert(ext_equal(xs+seq![VAR]+seq![],xs+seq![VAR]));
    scan(t,d,mmb,a,xs,s,0);
}


pub open spec fn index(t:Word,i:int)->int {
    inputs(t,i)+(if t.sub {8int} else {0int})
}

pub open spec fn uses(t:Word,s:Seq<int>)->bool {
    &&& links(t)
    &&& forall |i:int| 0<=i<64 ==> s[#[trigger] index(t,i)]==outputs(t,i)
}

proof fn checked_word(t:Word,s:Seq<int>)
    requires shape(s),uses(t,s),forall |j:int| 0<=j<20 ==> #[trigger] correct(s,j),
    ensures valid_word(t),
{
    assert forall |i:int| 0<=i<64 implies #[trigger] equation(t,i) by {
        let j=index(t,i);
        assert(0<=t.flags[i]<2 && 0<=t.flags[i+1]<2);
        assert(0<=j<16 && (j>=8)==t.sub);
        assert(j/4%2==digit(t.left as int,i) && j/2%2==digit(t.right as int,i) && j%2==t.flags[i]);
        assert(correct(s,j));
        assert(s[j]==outputs(t,i));
        assert(s[j]/2==digit(t.value as int,i) && s[j]%2==t.flags[i+1]);
    }
}

pub open spec fn guard_id(x:u64,g:Seq<int>,i:int)->int {
    16+2*g[i]+digit(x as int,i)
}

pub open spec fn guard(x:u64,g:Seq<int>,s:Seq<int>)->bool {
    &&& g.len()==65 && g[0]==0 && g[64]==1
    &&& forall |i:int| 0<=i<=64 ==> 0<= #[trigger] g[i]<2
    &&& forall |i:int| 0<=i<64 ==> s[#[trigger] guard_id(x,g,i)]==g[i+1]
}

proof fn zero_prefix(g:Seq<int>,s:Seq<int>,i:int)
    requires guard(0,g,s),correct(s,16),0<=i<=64,
    ensures high(0,i)==0,g[i]==0,
    decreases i,
{
    if i>0 {
        zero_prefix(g,s,i-1);
        assert(guard_id(0,g,i-1)==16);
        assert(s[16]==g[i] && g[i]>=0);
    }
}

proof fn nonzero(x:u64,g:Seq<int>,s:Seq<int>)
    requires guard(x,g,s),forall |j:int| 0<=j<20 ==> #[trigger] correct(s,j),
    ensures x>0,
{
    if x==0 {zero_prefix(g,s,64);}
}

// For quot and rem the dividend is first reduced by one. Only a
// remainder has a final addition or restoration subtraction.
pub struct Request {
    pub x:u64,
    pub positive:bool,
    pub quotient:bool,
    pub gx:Seq<int>,
    pub gy:Seq<int>,
    pub before:Word,
    pub after:Word,
    pub work:Run,
}

pub open spec fn visits(t:Word,j:int)->bool {
    exists |i:int| 0<=i<64 && #[trigger] index(t,i)==j
}

pub open spec fn visits_guard(x:u64,g:Seq<int>,j:int)->bool {
    exists |i:int| 0<=i<64 && #[trigger] guard_id(x,g,i)==j
}

pub open spec fn visited(v:Request,j:int)->bool {
    let w=v.work;
    ||| visits_guard(w.y,v.gy,j)
    ||| v.positive && (visits_guard(v.x,v.gx,j) || visits(v.before,j))
    ||| !v.quotient && visits(v.after,j)
    ||| exists |k:int| 0<=k<64 && visits(#[trigger] w.sub[k],j)
}

pub open spec fn final_word(v:Request,s:Seq<int>)->bool {
    let w=v.work;
    let t=v.after;
    &&& uses(t,s)
    &&& t.sub==!v.positive
    &&& t.left==if v.positive {w.r[0]} else {w.sub[0].left}
    &&& t.right==if v.positive {1u64} else if w.sub[0].flags[64]==1 {0u64} else {w.y}
}

pub open spec fn connected(v:Request,s:Seq<int>)->bool {
    let w=v.work;
    &&& guard(w.y,v.gy,s)
    &&& if v.positive {
        &&& guard(v.x,v.gx,s) && uses(v.before,s)
        &&& v.before.sub && v.before.left==v.x && v.before.right==1 && v.before.value==w.n
    } else {w.n==v.x}
    &&& w.r.len()==65 && w.r[64]==0 && w.sub.len()==64
    &&& forall |i:int| 0<=i<64 ==> #[trigger] step(w,i) && uses(w.sub[i],s)
    &&& !v.quotient ==> final_word(v,s)
    &&& forall |j:int| 0<=j<20 && #[trigger] s[j]>=0 ==> visited(v,j)
}

pub open spec fn outcome(v:Request)->bool {
    let w=v.work;
    &&& w.y>0 && (v.positive ==> v.x>0 && w.n==v.x-1 && v.before.flags[64]==0)
    &&& (!v.positive ==> w.n==v.x)
    &&& w.n==(w.q as int)*(w.y as int)+w.r[0] && w.r[0]<w.y
    &&& w.q==(w.n as int)/(w.y as int) && w.r[0]==(w.n as int)%(w.y as int)
    &&& !v.quotient ==> ({
        &&& v.after.flags[64]==0
        &&& v.after.value==w.r[0]+(if v.positive {1int} else {0int})
        &&& v.x==(w.q as int)*(w.y as int)+v.after.value
        &&& if v.positive {
            &&& 1<=v.after.value<=w.y
            &&& (v.after.value==w.y)==((v.x as int)%(w.y as int)==0)
        } else {v.after.value<w.y}
    })
    &&& forall |j:int| 0<=j<64 ==> (#[trigger] w.sub[j]).left==2*w.r[j+1]+digit(w.n as int,j)
}

proof fn division(v:Request,s:Seq<int>)
    requires shape(s),connected(v,s),forall |j:int| 0<=j<20 ==> #[trigger] correct(s,j),
    ensures outcome(v),run(v.work),
        forall |j:int| 0<=j<64 ==> #[trigger] valid_word(v.work.sub[j]),
        !v.quotient ==> valid_word(v.after),
{
    let w=v.work;
    nonzero(w.y,v.gy,s);
    assert forall |j:int| 0<=j<64 implies #[trigger] valid_word(w.sub[j]) by {
        assert(step(w,j));
        checked_word(w.sub[j],s);
    }
    assert(run(w));
    ordinary(w);
    if v.positive {
        nonzero(v.x,v.gx,s);
        checked_word(v.before,s);
        exact_word(v.before);
        assert(v.before.flags[64]==0 && w.n==v.x-1);
    }
    if !v.quotient {
        checked_word(v.after,s);
        if v.positive {
            positive(w,v.before,v.after);
            let x=v.x as int;
            let y=w.y as int;
            let q=w.q as int;
            if v.after.value==w.y {
                assert(x==(q+1)*y) by(nonlinear_arith) requires x==q*y+y;
                lemma_fundamental_div_mod_converse(x,y,q+1,0);
            } else {
                lemma_fundamental_div_mod_converse(x,y,q,v.after.value as int);
            }
        } else {
            assert(step(w,0));
            exact_word(w.sub[0]);
            exact_word(v.after);
            if w.sub[0].flags[64]==1 {
                assert(v.after.right==0 && v.after.value==w.r[0]);
            } else {
                assert(w.sub[0].left>=w.y && v.after.value==w.sub[0].value);
            }
        }
    }
}

// The candidate z comes only from the witness. Derive agreement with
// the sound table independently for each borrow or sum call.
pub open spec fn triple(v:Request,k:int)->int {
    if v.quotient {inputs(v.work.sub[k],63)} else {inputs(v.after,k)}
}

pub open spec fn answer(v:Request)->u64 {
    if v.quotient {v.work.q} else {v.after.value}
}

pub open spec fn bit_id(v:Request,k:int)->int {
    (if v.quotient {97int} else {89int})+triple(v,k)
}

pub open spec fn choice(v:Request,z:u64,k:int)->int {
    let b=digit(z as int,k);
    if v.quotient {1-b} else {b}
}

pub open spec fn bits(t:Expected,v:Request,z:u64,k:int)->Seq<u8>
    decreases 64-k,
{
    if k>=64 {seq![41u8]} else {
        call_text(t,bit_id(v,k),logic_args(t,choice(v,z,k),bits(t,v,z,k+1)))
    }
}

proof fn same_bits(t:Expected,u:Expected,v:Request,z:u64,k:int,s:Seq<int>)
    requires same_names(t,u),t.names@.len()>=129,connected(v,s),0<=k<=64,
    ensures bits(t,v,z,k)==bits(u,v,z,k),
    decreases 64-k,
{
    if k<64 {
        same_bits(t,u,v,z,k+1,s);
        assert(step(v.work,k));
        let h=bit_id(v,k);
        let p=choice(v,z,k);
        assert(0<=triple(v,k)<8);
        assert(t.names@[h].0@==u.names@[h].0@);
        assert(t.names@[p].0@==u.names@[p].0@);
        assert(t.names@[1-p].0@==u.names@[1-p].0@);
    }
}

proof fn read_bit(t:Expected,d:Seq<Definition>,a:Seq<App>,j:usize,rest:Seq<usize>,
    borrow:bool,k:int,p:int,tail:Seq<u8>)
    requires tables(d),clean_names(t.names@),t.names@.len()>=129,
        formed(a,t.names@.len() as int,0),a.len()<=usize::MAX,
        0<=k<8,0<=p<2,j<a.len(),rest.len()>0,expand(d,a,0,j as int)==Some(0usize),
        spells(a,t.names@,0,call_text(t,(if borrow {97int} else {89int})+k,
            logic_args(t,p,tail)),seq![j]+rest),
    ensures spells(a,t.names@,0,tail,rest),p==if borrow {flag_wire(k,true)} else {sum_wire(k)},
{
    crate::conversion::formal_marker();
    let h=(if borrow {97int} else {89int})+k;
    read_application(a,t.names@,0,j,rest,h,logic_args(t,p,tail));
    let xs=a[j as int].args@;
    assert(xs.len()==2);
    logic_leaves(t,p,a,j,rest,tail);
    let q=if borrow {flag_wire(k,true)} else {sum_wire(k)};
    assert(column_defs(d,k,true));
    bit_head(d,h,q);
    let child=xs[q] as int;
    assert(child<j);
    assert(expand(d,a,0,j as int)==expand(d,a,0,child));
    if p!=q {
        assert(leaf(a,child,1));
        assert(expand(d,a,0,child)==Some(1usize));
    }
}

proof fn recover(t:Word,k:int)
    requires links(t),0<=k<64,valid_word(t),
    ensures encoded(t,k),
{
    assert(equation(t,k));
    assert(0<=t.flags[k]<2 && 0<=t.flags[k+1]<2);
    column_identity(digit(t.left as int,k),digit(t.right as int,k),t.flags[k],t.sub);
}

spec fn derived(v:Request)->bool {
    &&& run(v.work)
    &&& forall |j:int| 0<=j<64 ==> #[trigger] valid_word(v.work.sub[j])
    &&& !v.quotient ==> links(v.after) && valid_word(v.after)
}

proof fn expected_choice(v:Request,k:int)
    requires derived(v),0<=k<64,
    ensures 0<=triple(v,k)<8,
        choice(v,answer(v),k)==if v.quotient {flag_wire(triple(v,k),true)} else {sum_wire(triple(v,k))},
{
    if v.quotient {
        assert(step(v.work,k));
        recover(v.work.sub[k],63);
    } else {
        recover(v.after,k);
    }
}

proof fn witness_scan(t:Expected,d:Seq<Definition>,a:Seq<App>,xs:Seq<usize>,
    v:Request,z:u64,k:int)
    requires tables(d),clean_names(t.names@),t.names@.len()>=129,
        formed(a,t.names@.len() as int,0),a.len()<=usize::MAX,
        derived(v),0<=k<=64,xs.len()+k==64,
        forall |p:int| 0<=p<xs.len() ==> #[trigger] xs[p]<a.len() && expand(d,a,0,xs[p] as int)==Some(0usize),
        spells(a,t.names@,0,bits(t,v,z,k),xs+seq![VAR]),
    ensures high(z as int,k)==high(answer(v) as int,k),
    decreases 64-k,
{
    if k==64 {
        bound(z,k);
        bound(answer(v),k);
    } else {
        let rest=xs.skip(1)+seq![VAR];
        let tail=bits(t,v,z,k+1);
        assert(ext_equal(seq![xs[0]]+rest,xs+seq![VAR]));
        expected_choice(v,k);
        read_bit(t,d,a,xs[0],rest,v.quotient,triple(v,k),choice(v,z,k),tail);
        assert(digit(z as int,k)==digit(answer(v) as int,k));
        assert forall |p:int| 0<=p<xs.skip(1).len() implies
            #[trigger] xs.skip(1)[p]<a.len() && expand(d,a,0,xs.skip(1)[p] as int)==Some(0usize) by {
            assert(xs.skip(1)[p]==xs[p+1]);
        }
        witness_scan(t,d,a,xs.skip(1),v,z,k+1);
    }
}

pub open spec fn pair(u:Expected,row:int,s:Seq<int>,v:Request,z:u64)->bool {
    &&& 0<=row && sound(u,2*row+1,s) && connected(v,s)
    &&& u.rows@[2*row].0@==call_text(u,2,bits(u,v,z,0))
}

pub proof fn from_pair(target:Seq<u8>,mmb:Seq<u8>,n:usize,u:Expected,row:int,s:Seq<int>,v:Request,z:u64)
    requires crate::checked(target,mmb,n),u.source.0@==target,
        crate::reference::established(crate::GENESIS@),
        crate::text::canonical_text(u),pair(u,row,s,v,z),
    ensures n==u.rows@.len(),z==answer(v),outcome(v),
{
    let k=2*row;
    let t=choose |t:Expected| t.source.0@==target && t.rows@.len()==n
        && #[trigger] crate::file::accepted(mmb,t) && crate::file::expanded(t)
        && crate::pairing(t.labels@)==Some(None)
        && crate::text::fixed(t) && crate::text::unique_names(t.names@) && crate::text::unique_names(t.labels@);
    crate::file::accepted_source(mmb,t);
    crate::text::checked_layout(t);
    crate::text::same_text(t,u);
    crate::text::names_clean(t);
    crate::text::primitive_names(t);
    let reference=choose |v:Expected| crate::text::canonical_text(v) && #[trigger] table_sources(v)
        && crate::reference::spelling(v);
    same_tables(t,reference);
    crate::file::inspect_expansion(t);
    let d=choose |d:Seq<Definition>| #[trigger] complete_library(t,d);
    tables_from_text(t,d);
    from_sound(t,d,mmb,u,k+1,s);
    division(v,s);
    same_bits(t,u,v,z,0,s);
    assert(t.names@[2].0@==u.names@[2].0@);
    assert(t.rows@[k].0@==call_text(t,2,bits(t,v,z,0)));
    assert(crate::file::conclusion(t,d,k));
    let (a,h,e)=choose |a:Seq<App>,h:usize,e:usize| #[trigger] conclusion_at(t,d,k,a,h,e);
    crate::conversion::formal_marker();
    let xs=a[e as int].args@;
    assert(ext_equal(seq![e]+seq![],seq![e]));
    read_application(a,t.names@,0,e,seq![],2,bits(t,v,z,0));
    assert(ext_equal(xs+seq![VAR]+seq![],xs+seq![VAR]));
    witness_scan(t,d,a,xs,v,z,0);
}

}
