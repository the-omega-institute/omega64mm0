//! Two checked boards for a restoring division. The receiver supplies the
//! original request and wiring. The quotient and bounds are conclusions.
use super::*;
pub mod construct;
pub mod crt;
pub use crt::{crt_wire,crt_last,crt_pair,residues,crt_formula,crt_unique,from_crt};
pub mod lanes;
pub mod clock;
pub mod hamilton;
pub mod counts;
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

// Read an incoming borrow without access to any proposed flags.
pub open spec fn trial_column(n:u64,y:u64,j:u64)->u64 {
    let bit=1u64 << j;
    let low=bit.wrapping_sub(1);
    8u64 | (if n & bit!=0 {4u64} else {0u64})
        | (if y & bit!=0 {2u64} else {0u64})
        | (if (n & low)<(y & low) {1u64} else {0u64})
}

pub(super) proof fn trial_digit(x:u64,j:u64)
    requires j<64,
    ensures high(x as int,j as int)==x>>j,
        (digit(x as int,j as int)==1)==(x & (1u64<<j)!=0),
    decreases j,
{
    if j>0 {
        let k=(j-1) as u64;
        trial_digit(x,k);
        assert((x>>k)/2u64==x>>j) by(bit_vector) requires j<64,j>0,k==j-1;
    } else {
        assert(x>>j==x) by(bit_vector) requires j==0;
    }
    assert(((x>>j)%2u64==1)==(x & (1u64<<j)!=0)) by(bit_vector);
}

proof fn trial_borrow(t:Word,j:u64)
    requires j<64,links(t),t.sub,valid_word(t),
    ensures ({
        let low=(1u64<<j).wrapping_sub(1);
        (t.flags[j as int]==1)==((t.left & low)<(t.right & low))
    }),
    decreases j,
{
    let x=t.left;
    let y=t.right;
    let low=(1u64<<j).wrapping_sub(1);
    if j>0 {
        let k=(j-1) as u64;
        let bit=1u64<<k;
        let prev=bit.wrapping_sub(1);
        trial_borrow(t,k);
        trial_digit(x,k);
        trial_digit(y,k);
        assert(equation(t,k as int));
        assert(0<=t.flags[k as int]<2 && 0<=t.flags[j as int]<2);
        assert(((x&low)<(y&low))==(
            ((x&bit)==0 && (y&bit)!=0) ||
            ((x&bit)==(y&bit) && (x&prev)<(y&prev))
        )) by(bit_vector) requires j>0,j<64,k==j-1,bit==1u64<<k,
            low==(1u64<<j).wrapping_sub(1),prev==bit.wrapping_sub(1);
        assert((x&bit)==(y&bit) <==> ((x&bit)!=0)==((y&bit)!=0))
            by(bit_vector) requires bit==1u64<<k;
    } else {
        assert(low==0 && x&low==0 && y&low==0)
            by(bit_vector) requires j==0,low==(1u64<<j).wrapping_sub(1);
    }
}

proof fn trial_slot(t:Word,j:u64)
    requires j<64,links(t),t.sub,valid_word(t),
    ensures index(t,j as int)==trial_column(t.left,t.right,j),
{
    trial_digit(t.left,j);
    trial_digit(t.right,j);
    trial_borrow(t,j);
    let a=digit(t.left as int,j as int) as u64;
    let b=digit(t.right as int,j as int) as u64;
    assert(0<=t.flags[j as int]<2);
    let c=t.flags[j as int] as u64;
    let slot=trial_column(t.left,t.right,j);
    assert(slot==8+4*a+2*b+c) by(bit_vector)
        requires a<=1,b<=1,c<=1,slot==(8u64 | (if a==1 {4u64} else {0u64})
          | (if b==1 {2u64} else {0u64}) | (if c==1 {1u64} else {0u64}));
}

// A proper prefix fits in 63 bits. When doubling y would overflow,
// using MAX as the modulus on these shorter prefixes is exact.
pub open spec fn trial(w:Run,i:int)->bool {
    let p=high(w.n as int,i);
    let d=w.y as int;
    let t=w.sub[i];
    &&& step(w,i) && valid_word(t) && result(t)
    &&& forall |j:u64| j<64 ==> #[trigger] index(t,j as int)==trial_column(t.left,w.y,j)
    &&& t.left==p%(2*d) && w.r[i]==p%d
    &&& t.left==((w.n>>(i as u64)) as int)%(2*d)
    &&& t.left<=p && t.left<2*d
    &&& i>0 && d>=9223372036854775808 ==> t.left==p%18446744073709551615int
}

pub open spec fn trials(w:Run)->bool {
    &&& w.y>0 && w.sub.len()==64 && w.r.len()==65
    &&& forall |i:int| 0<=i<64 ==> #[trigger] trial(w,i)
}

proof fn prefix_trials(w:Run)
    requires run(w),forall |j:int| 0<=j<64 ==> #[trigger] valid_word(w.sub[j]),
    ensures trials(w),
{
    assert forall |i:int| 0<=i<64 implies #[trigger] trial(w,i) by {
        assert(step(w,i));
        trial_digit(w.n,i as u64);
        exact_word(w.sub[i]);
        assert forall |j:u64| j<64 implies
            #[trigger] index(w.sub[i],j as int)==trial_column(w.sub[i].left,w.y,j) by {
            trial_slot(w.sub[i],j);
        }
        restore_all(w,i+1);
        restore(w,i);
        let p=high(w.n as int,i);
        let d=w.y as int;
        let q=high(w.q as int,i+1);
        let t=w.sub[i].left as int;
        lemma_fundamental_div_mod_converse(p,d,high(w.q as int,i),w.r[i] as int);
        assert(p==2*(q*d)+t);
        assert(p==q*(2*d)+t) by(nonlinear_arith) requires p==2*(q*d)+t;
        lemma_fundamental_div_mod_converse(p,2*d,q,t);
        if i>0 && d>=9223372036854775808 {
            bounded_prefix(w.n,i-1);
            assert(p==high(w.n as int,i-1)/2);
            lemma_fundamental_div_mod_converse(p,2*d,0,p);
            lemma_fundamental_div_mod_converse(p,18446744073709551615int,0,p);
        }
    }
}

pub proof fn ordinary(w:Run)
    requires run(w),forall |j:int| 0<=j<64 ==> #[trigger] valid_word(w.sub[j]),
    ensures trials(w),w.n==(w.q as int)*(w.y as int)+w.r[0],w.r[0]<w.y,
        w.q==(w.n as int)/(w.y as int),w.r[0]==(w.n as int)%(w.y as int),
        forall |j:int| 0<=j<64 ==> (#[trigger] w.sub[j]).left==2*w.r[j+1]+digit(w.n as int,j),
{
    restore_all(w,0);
    prefix_trials(w);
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

// A sound board has a literal ok exactly where the source trace
// requires no definition. A used entry with value zero is still a call.
spec fn sound_ids(s:Seq<int>)->Seq<usize> {
    Seq::new(64,|j:int| if j>=20 || s[j]<0 {0usize}
        else if j<16 {(113+j) as usize} else {(9+j-16) as usize})
}

spec fn replayed_slots(d:Seq<Definition>,s:Seq<int>)->bool {
    &&& shape(s)
    &&& forall |j:int| 0<=j<20 && #[trigger] s[j]>=0 ==> s[j]==construct::replay_entry(d,j)
}

proof fn spell_entries(t:Expected,d:Seq<Definition>,s:Seq<int>,a:Seq<App>,j:int)
    requires fixed_library(t,d),replayed_slots(d,s),instance(d,sound_ids(s),a),0<=j<=64,
    ensures column_bytes(t,a,j)==entries(t,s,j),
    decreases 64-j,
{
    if j<64 {
        spell_entries(t,d,s,a,j+1);
        let c=a[j+2];
        let tail=entries(t,s,j+1);
        assert(c.id==sound_ids(s)[j]);
        if j>=20 || s[j]<0 {return;}
        let p=s[j];
        assert(p==construct::replay_entry(d,j));
        assert(head(d,c.id as int)==Some(expected_slot(c.id as int) as usize));
        assert(head(d,c.id as int)==Some(p as usize));
        if j<16 {
            let w=local(j,p);
            reveal_with_fuel(high,2);
            assert(outputs(w,1)==p && c.args@.len()==4);
            assert forall |k:int| 0<=k<4 implies #[trigger] c.args@[k]<2 by {
                assert(c.args@[k]==if k==p {0usize} else {1usize});
            }
            spell_four_local(t,c.args@,w,p,0,tail);
        } else {
            assert(c.args@.len()==2);
            assert(c.args@[0]<=1 && c.args@[1]<=1);
            spell_binary(t,c.args@,p,tail);
        }
    }
}

pub(super) proof fn spell_four_local(t:Expected,xs:Seq<usize>,w:Word,p:int,k:int,b:Seq<u8>)
    requires xs.len()==4,outputs(w,1)==p,0<=k<=4,
        forall |j:int| 0<=j<4 ==> #[trigger] xs[j]==if j==p {0usize} else {1usize},
    ensures literals(t,xs,k,b)==args_text(t,w,1,k,b),
    decreases 4-k,
{
    if k<4 {spell_four_local(t,xs,w,p,k+1,b);}
}

fn sound_board(t:Expected,p:&alloc::vec::Vec<usize>,used:&[bool;20],
    Ghost(d):Ghost<Seq<Definition>>,Ghost(s):Ghost<Seq<int>>)->(a:alloc::vec::Vec<App>)
    requires fixed_library(t,d),projections(d,p@),crate::text::source(t),replayed_slots(d,s),
        forall |j:int| 0<=j<20 ==> (#[trigger] used@[j])==(s[j]>=0),
    ensures instance(d,sound_ids(s),a@),
        call_text(t,2,column_bytes(t,a@,0))==call_text(t,2,entries(t,s,0)),
        crate::file::derivation(t,d,call_text(t,2,entries(t,s,0)),a@,66,67),
{
    let mut ids=alloc::vec::Vec::new();
    while ids.len()<64
        invariant ids.len()<=64,
            forall |j:int| 0<=j<20 ==> (#[trigger] used@[j])==(s[j]>=0),
            forall |j:int| 0<=j<ids.len() ==> #[trigger] ids@[j]==sound_ids(s)[j] &&
                (ids@[j]==0 || 9<=ids@[j]<13 || 113<=ids@[j]<129),
        decreases 64-ids.len(),
    {
        let j=ids.len();
        let id=if j>=20 || !used[j] {0usize} else if j<16 {113+j} else {9+(j-16)};
        assert(id==sound_ids(s)[j as int]);
        ids.push(id);
    }
    assert(ext_equal(ids@,sound_ids(s)));
    let a=select_board(&ids,p,Ghost(t),Ghost(d));
    proof {
        write_board(t,d,a@,ids@);
        spell_entries(t,d,s,a@,0);
    }
    a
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
    requires prefix_names(t,u),shape(s),0<=j<=64,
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

// A trial slot is present precisely when some shifted prefix and column
// select it. Guards and the initial/final adjustments are separate visits.
pub proof fn trial_visits(w:Run,slot:u64)
    requires trials(w),8<=slot<16,
    ensures (exists |i:int| 0<=i<64 && visits(#[trigger] w.sub[i],slot as int))
        <==> (exists |k:u64,j:u64| k<64 && j<64 &&
            #[trigger] trial_column((((w.n>>k) as int)%(2*w.y)) as u64,w.y,j)==slot),
{
    if exists |i:int| 0<=i<64 && visits(#[trigger] w.sub[i],slot as int) {
        let i=choose |i:int| 0<=i<64 && visits(#[trigger] w.sub[i],slot as int);
        let t=w.sub[i];
        let j=choose |j:int| 0<=j<64 && #[trigger] index(t,j)==slot;
        assert(trial(w,i));
        assert(trial_column((((w.n>>(i as u64)) as int)%(2*w.y)) as u64,w.y,j as u64)==slot);
    }
    if exists |k:u64,j:u64| k<64 && j<64 &&
        #[trigger] trial_column((((w.n>>k) as int)%(2*w.y)) as u64,w.y,j)==slot {
        let (k,j)=choose |k:u64,j:u64| k<64 && j<64 &&
            #[trigger] trial_column((((w.n>>k) as int)%(2*w.y)) as u64,w.y,j)==slot;
        assert(trial(w,k as int));
        assert(index(w.sub[k as int],j as int)==slot);
        assert(visits(w.sub[k as int],slot as int));
    }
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
    &&& trials(w)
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

proof fn same_bits(t:Expected,u:Expected,v:Request,z:u64,k:int)
    requires prefix_names(t,u),derived(v),0<=k<=64,
    ensures bits(t,v,z,k)==bits(u,v,z,k),
    decreases 64-k,
{
    if k<64 {
        same_bits(t,u,v,z,k+1);
        if v.quotient {assert(step(v.work,k));}
        let h=bit_id(v,k);
        let p=choice(v,z,k);
        assert(0<=triple(v,k)<8);
        assert(t.names@[h].0@==u.names@[h].0@);
        assert(t.names@[p].0@==u.names@[p].0@);
        assert(t.names@[1-p].0@==u.names@[1-p].0@);
    }
}

pub(super) proof fn read_bit(t:Expected,d:Seq<Definition>,a:Seq<App>,j:usize,rest:Seq<usize>,
    borrow:bool,k:int,p:int,tail:Seq<u8>)
    requires tables(d),clean_names(t.names@),t.names@.len()>=129,
        formed(a,t.names@.len() as int,0),a.len()<=usize::MAX,
        0<=k<8,0<=p<2,j<a.len(),rest.len()>0,expand(d,a,0,j as int)==Some(0usize),
        spells(a,t.names@,0,call_text(t,(if borrow {97int} else {89int})+k,
            logic_args(t,p,tail)),seq![j]+rest),
    ensures spells(a,t.names@,0,tail,rest),p==if borrow {flag_wire(k,true)} else {sum_wire(k)},
        a[j as int].id==(if borrow {97int} else {89int})+k,
        head(d,a[j as int].id as int)==Some(p as usize),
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
    &&& v.quotient ==> run(v.work)
    &&& v.quotient ==> forall |j:int| 0<=j<64 ==> #[trigger] valid_word(v.work.sub[j])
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

// Bind both declarations to one reconstructed request. Only the selected
// definition numbers and the set of used entries are needed to print it.
spec fn witness_ids(v:Request)->Seq<usize> {
    Seq::new(64,|i:int|bit_id(v,i) as usize)
}

proof fn spell_witness(t:Expected,d:Seq<Definition>,v:Request,a:Seq<App>,i:int)
    requires fixed_library(t,d),derived(v),instance(d,witness_ids(v),a),0<=i<=64,
    ensures column_bytes(t,a,i)==bits(t,v,answer(v),i),
    decreases 64-i,
{
    if i<64 {
        spell_witness(t,d,v,a,i+1);
        expected_choice(v,i);
        let c=a[i+2];
        let p=choice(v,answer(v),i);
        assert(c.id==witness_ids(v)[i]);
        assert(c.id==bit_id(v,i));
        assert(head(d,c.id as int)==Some(expected_slot(c.id as int) as usize));
        assert(expected_slot(c.id as int)==p);
        assert(c.args@.len()==2 && c.args@[0]<=1 && c.args@[1]<=1);
        spell_binary(t,c.args@,p,bits(t,v,answer(v),i+1));
    }
}

pub closed spec fn routed(d:Seq<Definition>,v:Request,s:Seq<int>,
    ids:[usize;64],used:[bool;20])->bool {
    &&& derived(v) && replayed_slots(d,s)
    &&& ids@==witness_ids(v)
    &&& forall |j:int| 0<=j<20 ==> (#[trigger] used@[j])==(s[j]>=0)
}

proof fn fill_routes(v:Request,s:Seq<int>,n:int)->(r:([usize;64],[bool;20]))
    requires 0<=n<=64,derived(v),shape(s),
    ensures forall |i:int| 0<=i<n ==> (#[trigger] r.0@[i])==bit_id(v,i),
        forall |j:int| 0<=j<n && j<20 ==> (#[trigger] r.1@[j])==(s[j]>=0),
    decreases n,
{
    if n==0 {
        (vstd::array::spec_array_fill_for_copy_type::<usize,64>(0usize),
         vstd::array::spec_array_fill_for_copy_type::<bool,20>(false))
    } else {
        let i=n-1;
        let (a,b)=fill_routes(v,s,i);
        expected_choice(v,i);
        (vstd::array::spec_array_update(a,i,bit_id(v,i) as usize),
         if i<20 {vstd::array::spec_array_update(b,i,s[i]>=0)} else {b})
    }
}

proof fn routes(d:Seq<Definition>,v:Request,s:Seq<int>)->(r:([usize;64],[bool;20]))
    requires derived(v),replayed_slots(d,s),
    ensures routed(d,v,s,r.0,r.1),
{
    let (ids,used)=fill_routes(v,s,64);
    assert(ext_equal(ids@,witness_ids(v)));
    (ids,used)
}

// A final sum needs the exact table used by the entire calculation,
// even if its last word alone would use fewer slots.
proof fn last_routes(t:Expected,d:Seq<Definition>,v:Request,s:Seq<int>)
    ->(r:([usize;64],[bool;20]))
    requires fixed_library(t,d),!v.quotient,uses(v.after,s),replayed_slots(d,s),
    ensures routed(d,v,s,r.0,r.1),
{
    assert forall |j:int| 0<=j<20 implies #[trigger] correct(s,j) by {
        if s[j]>=0 {
            construct::entry_matches(t,d,j);
            if j<16 {construct::entry_correct(j);}
        }
    }
    checked_word(v.after,s);
    routes(d,v,s)
}

pub fn table_source(t:Expected,p:&alloc::vec::Vec<usize>,ids:&[usize;64],used:&[bool;20],
    Ghost(d):Ghost<Seq<Definition>>,Ghost(v):Ghost<Request>,Ghost(s):Ghost<Seq<int>>)
    ->(src:alloc::vec::Vec<u8>)
    requires crate::text::canonical_text(t),crate::text::source(t),fixed_library(t,d),
        t.bodies@.len()==126,t.labels@.len()==2,projections(d,p@),routed(d,v,s,*ids,*used),
    ensures sized_reference(t) ==> sized_pair(src@),
        exists |u:Expected| #[trigger] constructed(t,u,d,src@) && construct::row_matches(u,0,v,s),
{
    let cells=vstd::slice::slice_to_vec(ids.as_slice());
    assert forall |i:int| 0<=i<64 implies 89<= #[trigger] cells@[i]<105 by {
        expected_choice(v,i);
        assert(cells@[i]==witness_ids(v)[i]);
    }
    let a=select_board(&cells,p,Ghost(t),Ghost(d));
    proof {
        write_board(t,d,a@,cells@);
        spell_witness(t,d,v,a@,0);
    }
    let b=sound_board(t,p,used,Ghost(d),Ghost(s));
    assert forall |i:int| 0<=i<64 implies inline_id(#[trigger] sound_ids(s)[i]) by {}
    let first=board_data(t,&a,Ghost(d),Ghost(cells@));
    let second=board_data(t,&b,Ghost(d),Ghost(sound_ids(s)));
    let src=paired_source(t,first.as_slice(),second.as_slice(),Ghost(d),Ghost(a@),Ghost(b@));
    proof {
        let u=choose |u:Expected| #[trigger] crate::text::replaced(t,u,first@,second@)
            && crate::text::canonical_text(u) && fixed_library(u,d) && crate::file::expanded(u)
            && crate::pairing(u.labels@)==crate::pairing(t.labels@);
        assert(constructed(t,u,d,src@));
        assert(prefix_names(t,u));
        same_bits(t,u,v,answer(v),0);
        same_entries(t,u,s,0);
        assert(construct::row_matches(u,0,v,s));
    }
    src
}

// Recover the word from the actual application heads. A borrow
// encodes a quotient bit with the opposite polarity to a sum.
pub(super) open spec fn read_output(d:Seq<Definition>,a:Seq<App>,xs:Seq<usize>)->int
    decreases xs.len(),
{
    if xs.len()==0 {0} else {
        let h=a[xs[0] as int].id as int;
        let slot=construct::read_slot(d,h);
        let b=if h<97 {slot} else {1-slot};
        b+2*read_output(d,a,xs.skip(1))
    }
}

proof fn witness_scan(t:Expected,d:Seq<Definition>,a:Seq<App>,xs:Seq<usize>,
    v:Request,z:u64,k:int)
    requires tables(d),clean_names(t.names@),t.names@.len()>=129,
        formed(a,t.names@.len() as int,0),a.len()<=usize::MAX,
        derived(v),0<=k<=64,xs.len()+k==64,
        forall |p:int| 0<=p<xs.len() ==> #[trigger] xs[p]<a.len() && expand(d,a,0,xs[p] as int)==Some(0usize),
        spells(a,t.names@,0,bits(t,v,z,k),xs+seq![VAR]),
    ensures high(z as int,k)==high(answer(v) as int,k),high(z as int,k)==read_output(d,a,xs),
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
        assert(high(z as int,k)==digit(z as int,k)+2*high(z as int,k+1));
    }
}

pub open spec fn pair(u:Expected,row:int,s:Seq<int>,v:Request,z:u64)->bool {
    &&& 0<=row && sound(u,2*row+1,s) && connected(v,s)
    &&& u.rows@[2*row].0@==call_text(u,2,bits(u,v,z,0))
}

pub(super) open spec fn checked_layout<'a>(target:Seq<u8>,mmb:Seq<u8>,n:usize)->Expected<'a> {
    choose |t:Expected| t.source.0@==target && t.rows@.len()==n
        && #[trigger] crate::file::accepted(mmb,t) && crate::file::expanded(t)
        && crate::pairing(t.labels@)==Some(None)
        && crate::text::fixed(t) && crate::text::unique_names(t.names@) && crate::text::unique_names(t.labels@)
}

pub(super) open spec fn definitions(t:Expected)->Seq<Definition> {
    choose |d:Seq<Definition>| #[trigger] complete_library(t,d)
}

// Only meaningful for a checked pair. The operands, guessed result,
// labels and replay table are not parameters of this reading.
pub closed spec fn checked_output(target:Seq<u8>,mmb:Seq<u8>,n:usize,row:int)->int {
    let t=checked_layout(target,mmb,n);
    witness_value(t,definitions(t),2*row)
}

pub(super) proof fn output_at(target:Seq<u8>,m:Seq<u8>,n:usize,row:int)
    ensures ({
        let t=checked_layout(target,m,n);
        checked_output(target,m,n,row)==witness_value(t,definitions(t),2*row)
    }),
{
}

proof fn open_sound(target:Seq<u8>,mmb:Seq<u8>,n:usize,u:Expected,row:int,s:Seq<int>)
    -> (data:(Expected,Seq<Definition>))
    requires crate::checked(target,mmb,n),u.source.0@==target,
        crate::reference::established(crate::GENESIS@),
        crate::text::canonical_text(u),0<=row,sound(u,2*row+1,s),
    ensures data.0==checked_layout(target,mmb,n),data.1==definitions(data.0),
        n==u.rows@.len(),same_names(data.0,u),clean_names(data.0.names@),
        data.0.names@.len()>=129,data.0.rows@.len()==n,
        data.0.rows@[2*row].0@==u.rows@[2*row].0@,
        tables(data.1),complete_library(data.0,data.1),
        forall |j:int| 0<=j<20 ==> #[trigger] correct(s,j),
{
    let k=2*row;
    let t=checked_layout(target,mmb,n);
    crate::file::accepted_source(mmb,t);
    crate::text::checked_layout(t);
    crate::text::same_text(t,u);
    crate::text::names_clean(t);
    crate::text::primitive_names(t);
    let reference=choose |v:Expected| crate::text::canonical_text(v) && #[trigger] table_sources(v)
        && crate::reference::spelling(v);
    same_tables(t,reference);
    crate::file::inspect_expansion(t);
    let d=definitions(t);
    tables_from_text(t,d);
    from_sound(t,d,mmb,u,k+1,s);
    (t,d)
}

pub(super) open spec fn witness_value(t:Expected,d:Seq<Definition>,k:int)->int {
    let (a,h,e)=choose |a:Seq<App>,h:usize,e:usize| #[trigger] conclusion_at(t,d,k,a,h,e);
    read_output(d,a,a[e as int].args@)
}

proof fn close_witness(t:Expected,d:Seq<Definition>,u:Expected,k:int,v:Request,z:u64)
    requires derived(v),same_names(t,u),clean_names(t.names@),t.names@.len()>=129,
        tables(d),complete_library(t,d),0<=k<t.rows@.len(),k<u.rows@.len(),
        t.rows@[k].0@==u.rows@[k].0@,u.rows@[k].0@==call_text(u,2,bits(u,v,z,0)),
    ensures z==answer(v),z==witness_value(t,d,k),
{
    same_bits(t,u,v,z,0);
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

// A sum witness uses the final word of a request. There are no division
// steps or sound-table slots in the direct add/subtract format.
pub open spec fn sum_witness(w:Word)->Request {
    Request{x:0,positive:false,quotient:false,gx:seq![],gy:seq![],
        before:w,after:w,work:Run{n:0,y:0,q:0,r:seq![],sub:seq![]}}
}

pub(super) proof fn sum_output(t:Expected,m:Seq<u8>,row:int,w:Word,z:u64)
    requires crate::reference::established(crate::GENESIS@),crate::text::canonical_text(t),
        crate::checked(t.source.0@,m,t.rows@.len() as usize),
        w==canonical(w.left,w.right,w.sub),0<=2*row<t.rows@.len(),
        t.rows@[2*row].0@==call_text(t,2,bits(t,sum_witness(w),z,0)),
    ensures z==w.value,z==checked_output(t.source.0@,m,t.rows@.len() as usize,row),
{
    let u=checked_layout(t.source.0@,m,t.rows@.len() as usize);
    crate::file::accepted_source(m,u);
    crate::text::checked_layout(u);
    crate::text::same_text(u,t);
    crate::text::names_clean(u);
    let d=definitions(u);
    let reference=choose |v:Expected| crate::text::canonical_text(v) && #[trigger] table_sources(v)
        && crate::reference::spelling(v);
    same_tables(u,reference);
    crate::file::inspect_expansion(u);
    tables_from_text(u,d);
    all_inputs(w.left,w.right,w.sub);
    assert forall |i:int| 0<=i<64 implies #[trigger] equation(w,i) by {
        assert(encoded(w,i));
        column_identity(digit(w.left as int,i),digit(w.right as int,i),w.flags[i],w.sub);
    }
    close_witness(u,d,t,2*row,sum_witness(w),z);
}

pub proof fn from_pair(target:Seq<u8>,mmb:Seq<u8>,n:usize,u:Expected,row:int,s:Seq<int>,v:Request,z:u64)
    requires crate::checked(target,mmb,n),u.source.0@==target,
        crate::reference::established(crate::GENESIS@),
        crate::text::canonical_text(u),pair(u,row,s,v,z),
    ensures n==u.rows@.len(),z==answer(v),outcome(v),z==checked_output(target,mmb,n,row),
{
    let (t,d)=open_sound(target,mmb,n,u,row,s);
    division(v,s);
    close_witness(t,d,u,2*row,v,z);
}

// A clock line reuses the same entries at every Euclidean division.
// The initial and final counter words are never supplied as answers.
pub struct Clock {
    pub x:u64,
    pub y:u64,
    pub rounds:Seq<Run>,
    pub guards:Seq<Seq<int>>,
    pub counts:Seq<Word>,
}

pub open spec fn clock_step(c:Clock,s:Seq<int>,k:int)->bool {
    let w=c.rounds[k];
    let t=c.counts[k];
    &&& guard(w.y,c.guards[k],s)
    &&& w.r.len()==65 && w.r[64]==0 && w.sub.len()==64
    &&& forall |i:int| 0<=i<64 ==> #[trigger] step(w,i) && uses(w.sub[i],s)
    &&& w.n==if k==0 {c.x} else {c.rounds[k-1].y}
    &&& w.y==if k==0 {c.y} else {c.rounds[k-1].r[0]}
    &&& uses(t,s) && !t.sub && t.right==1
    &&& t.left==if k==0 {0u64} else {c.counts[k-1].value}
}

pub open spec fn clock_visit(c:Clock,k:int,j:int)->bool {
    let w=c.rounds[k];
    ||| visits_guard(w.y,c.guards[k],j)
    ||| visits(c.counts[k],j)
    ||| exists |i:int| 0<=i<64 && visits(#[trigger] w.sub[i],j)
}

pub open spec fn clock_links(c:Clock,s:Seq<int>)->bool {
    let n=c.rounds.len();
    &&& n>0 && c.guards.len()==n && c.counts.len()==n
    &&& forall |k:int| 0<=k<n ==> #[trigger] clock_step(c,s,k)
    &&& c.rounds[n-1].r[0]==0
    &&& forall |j:int| 0<=j<20 && #[trigger] s[j]>=0 ==> exists |k:int|
        0<=k<n && #[trigger] clock_visit(c,k,j)
}

pub open spec fn ticks(a:u64,b:u64)->nat
    decreases b,
{
    if b==0 {0} else {1+ticks(b,(a%b) as u64)}
}

pub open spec fn guard_step(y:u64,g:Seq<int>,j:int)->bool {
    (g[j+1]==1) <==> (g[j]==1 || digit(y as int,j)==1)
}

pub open spec fn guard_steps(c:Clock,k:int)->bool {
    forall |j:int| 0<=j<64 ==> #[trigger] guard_step(c.rounds[k].y,c.guards[k],j)
}

pub open spec fn transition(c:Clock,k:int)->bool {
    let w=c.rounds[k];
    &&& trials(w)
    &&& w.y>0 && w.r[0]<w.y
    &&& w.r[0]==(w.n as int)%(w.y as int)
    &&& w.n==(w.q as int)*(w.y as int)+w.r[0]
    &&& (w.r[0]==0)==(k+1==c.rounds.len())
    &&& guard_steps(c,k) && valid_word(c.counts[k]) && c.counts[k].left==k
    &&& c.counts[k].value==k+1 && c.counts[k].flags[64]==0
}

proof fn clock_divide(c:Clock,s:Seq<int>,k:int)
    requires clock_links(c,s),shape(s),0<=k<c.rounds.len(),
        forall |j:int| 0<=j<20 ==> #[trigger] correct(s,j),
    ensures trials(c.rounds[k]),c.rounds[k].y>0,c.rounds[k].r[0]<c.rounds[k].y,
        guard_steps(c,k),
        c.rounds[k].r[0]==(c.rounds[k].n as int)%(c.rounds[k].y as int),
        c.rounds[k].n==(c.rounds[k].q as int)*(c.rounds[k].y as int)+c.rounds[k].r[0],
        valid_word(c.counts[k]),
{
    let w=c.rounds[k];
    assert(clock_step(c,s,k));
    nonzero(w.y,c.guards[k],s);
    let g=c.guards[k];
    assert forall |j:int| 0<=j<64 implies #[trigger] guard_step(w.y,g,j) by {
        let id=guard_id(w.y,g,j);
        assert(0<=g[j]<2 && 0<=g[j+1]<2);
        assert(correct(s,id) && s[id]==g[j+1]);
    }
    assert forall |i:int| 0<=i<64 implies #[trigger] valid_word(w.sub[i]) by {
        assert(step(w,i));
        checked_word(w.sub[i],s);
    }
    ordinary(w);
    checked_word(c.counts[k],s);
}

// The divisor loses at least one at each step. This bounds the actual
// counter before proving the increment and excludes wraparound.
proof fn clock_prefix(c:Clock,s:Seq<int>,k:int)
    requires clock_links(c,s),shape(s),0<=k<c.rounds.len(),
        forall |j:int| 0<=j<20 ==> #[trigger] correct(s,j),
    ensures transition(c,k),c.rounds[k].y+k<=c.y,valid_word(c.counts[k]),
    decreases k,
{
    assert(clock_step(c,s,k));
    clock_divide(c,s,k);
    if k>0 {clock_prefix(c,s,k-1);}
    assert(c.rounds[k].y+k<=c.y);
    assert(c.counts[k].left==k && k<u64::MAX);
    exact_word(c.counts[k]);
    if k+1<c.rounds.len() {
        assert(clock_step(c,s,k+1));
        nonzero(c.rounds[k+1].y,c.guards[k+1],s);
    }
}

proof fn clock_suffix(c:Clock,s:Seq<int>,k:int)
    requires clock_links(c,s),0<=k<c.rounds.len(),
        forall |i:int| 0<=i<c.rounds.len() ==> #[trigger] transition(c,i),
    ensures ticks(c.rounds[k].n,c.rounds[k].y)==c.rounds.len()-k,
    decreases c.rounds.len()-k,
{
    let w=c.rounds[k];
    assert(transition(c,k));
    assert(ticks(w.n,w.y)==1+ticks(w.y,w.r[0]));
    if k+1<c.rounds.len() {
        assert(clock_step(c,s,k+1));
        clock_suffix(c,s,k+1);
    } else {
        assert(w.r[0]==0 && ticks(w.y,0)==0);
    }
}

// Only the final add is read from the witness. Previous increments
// and all division rounds are checked against the shared sound entries.
pub open spec fn counter(c:Clock)->Request {
    let last=c.rounds.len()-1;
    Request{x:c.x,positive:false,quotient:false,gx:seq![],gy:c.guards[last],
        before:c.counts[last],after:c.counts[last],work:c.rounds[last]}
}

pub open spec fn clock_pair(u:Expected,row:int,s:Seq<int>,c:Clock,z:u64)->bool {
    &&& 0<=row && sound(u,2*row+1,s) && clock_links(c,s)
    &&& u.rows@[2*row].0@==call_text(u,2,bits(u,counter(c),z,0))
}

pub proof fn from_clock(target:Seq<u8>,mmb:Seq<u8>,n:usize,u:Expected,row:int,s:Seq<int>,c:Clock,z:u64)
    requires crate::checked(target,mmb,n),u.source.0@==target,
        crate::reference::established(crate::GENESIS@),
        crate::text::canonical_text(u),clock_pair(u,row,s,c,z),
    ensures n==u.rows@.len(),c.y>0,1<=z<=c.y,z<=92,z==ticks(c.x,c.y),z==c.rounds.len(),
        z==checked_output(target,mmb,n,row),
        forall |i:int| 0<=i<c.rounds.len() ==> #[trigger] transition(c,i),
{
    let (t,d)=open_sound(target,mmb,n,u,row,s);
    assert forall |i:int| 0<=i<c.rounds.len() implies #[trigger] transition(c,i) by {
        clock_prefix(c,s,i);
    }
    clock_suffix(c,s,0);
    clock_limit(c.x,c.y);
    assert(clock_step(c,s,0));
    let last=c.rounds.len()-1;
    clock_prefix(c,s,last);
    assert(clock_step(c,s,last));
    close_witness(t,d,u,2*row,counter(c),z);
}

// The first division need not be ordered. Its tail is strictly ordered.
// k remaining divisions there require at least (F(k+2), F(k+1)).
spec fn adjacent(k:int)->(int,int)
    decreases k,
{
    if k<=0 {(1int,1int)} else {
        let (a,b)=adjacent(k-1);
        (a+b,a)
    }
}

proof fn ordered_lower(x:u64,y:u64,k:int)
    requires x>y,1<=k<=ticks(x,y),
    ensures x>=adjacent(k).0,y>=adjacent(k).1,
    decreases k,
{
    if y==0 {assert(ticks(x,0)==0);}
    if k==1 {
        assert(adjacent(0)==(1int,1int));
    } else {
        let r=x%y;
        assert(k-1<=ticks(y,r));
        ordered_lower(y,r,k-1);
        let a=x as int;
        let b=y as int;
        assert(a>=b+r) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a,b);
            assert(a/b>=1);
            assert(b*(a/b)>=b) by(nonlinear_arith) requires b>0,a/b>=1;
        }
    }
}

pub proof fn clock_limit(x:u64,y:u64)
    ensures ticks(x,y)<=92,
{
    if ticks(x,y)>92 {
        if y==0 {assert(ticks(x,y)==0);}
        ordered_lower(y,x%y,92);
        assert(adjacent(92).0==19740274219868223167int) by(compute_only);
    }
}
}
