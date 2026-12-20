//! Signed dot products and Hamilton components. Each of the four
//! products uses 16 pairs of word operations and one accumulator update.
use super::*;

verus! {

pub struct Path {
    pub x:u64,
    pub y:u64,
    pub k:u64,
    pub conjugate:bool,
    pub words:Seq<Word>,
}

pub open spec fn raw(x:u64,i:u64)->int {
    ((x >> ((16*(3-i)) as u64))%65536) as int
}

pub open spec fn lane(x:u64,i:u64)->int {
    let a=raw(x,i);
    if a>=32768 {a-65536} else {a}
}

pub open spec fn negative(p:Path,i:u64)->bool {
    let j=i^p.k;
    let rev=i!=0 && j!=0 && (i==j || (i==2 && j==1) || (i==3 && j==2) || (i==1 && j==3));
    rev!=(p.conjugate && i!=0)
}

pub open spec fn term(p:Path,i:u64)->int {
    signed(negative(p,i),lane(p.x,i)*lane(p.y,i^p.k))
}

pub open spec fn component(p:Path)->int {
    term(p,0)+term(p,1)+term(p,2)+term(p,3)
}

pub open spec fn dot(x:u64,y:u64)->int {
    lane(x,0)*lane(y,0)+lane(x,1)*lane(y,1)+lane(x,2)*lane(y,2)+lane(x,3)*lane(y,3)
}

// Bit 15 contributes a negative weight. Only the left factor is
// sign extended before the table reads its bits.
pub open spec fn round(p:Path,i:int,k:int)->bool {
    let at=33*i+2*(15-k);
    let a=p.words[at];
    let b=p.words[at+1];
    let bit=digit(raw(p.y,(i as u64)^p.k),k);
    &&& !a.sub && a.left==a.right
    &&& a.left==if k==15 {0u64} else {p.words[at-1].value}
    &&& b.sub==(k==15) && b.left==a.value
    &&& b.right==if bit==0 {0int} else {lane(p.x,i as u64)%18446744073709551616int}
}

pub open spec fn accumulate(p:Path,i:int)->bool {
    let a=p.words[33*i+32];
    &&& a.left==if i==0 {0u64} else {p.words[33*i-1].value}
    &&& a.sub==negative(p,i as u64)
    &&& a.right==p.words[33*i+31].value
}

pub open spec fn wiring(p:Path,s:Seq<int>)->bool {
    &&& p.k<4 && p.words.len()==132
    &&& forall |h:int| 0<=h<132 ==> uses(#[trigger] p.words[h],s)
    &&& forall |j:int| 0<=j<20 && #[trigger] s[j]>=0 ==>
        exists |h:int| 0<=h<132 && visits(#[trigger] p.words[h],j)
    &&& forall |i:int,k:int| 0<=i<4 && 0<=k<16 ==> #[trigger] round(p,i,k)
    &&& forall |i:int| 0<=i<4 ==> #[trigger] accumulate(p,i)
}

pub open spec fn last(p:Path)->Request {
    let w=p.words[131];
    Request{x:0,positive:false,quotient:false,gx:seq![],gy:seq![],
        before:w,after:w,work:Run{n:0,y:0,q:0,r:seq![],sub:seq![]}}
}

pub open spec fn pair(u:Expected,row:int,s:Seq<int>,p:Path,t:u64)->bool {
    &&& 0<=row && sound(u,2*row+1,s) && wiring(p,s)
    &&& u.rows@[2*row].0@==call_text(u,2,bits(u,last(p),t,0))
}

spec fn certified(p:Path)->bool {
    forall |h:int| 0<=h<132 ==> result(#[trigger] p.words[h])
}

spec fn prefix(b:int,k:int)->int {
    if k==16 {0int}
    else {high(b,k) - if b>=32768 {radix(16-k)} else {0int}}
}

proof fn extend(b:int,k:int)
    requires 0<=b<65536,0<=k<16,
    ensures prefix(b,k)==2*prefix(b,k+1)+signed(k==15,digit(b,k)),
{
    assert(high(b,k)==2*high(b,k+1)+digit(b,k));
    if k==15 {
        reveal_with_fuel(high,17);
        assert(high(b,15)==b/32768);
        assert(radix(1)==2) by(compute_only);
    } else {
        assert(radix(16-k)==2*radix(16-(k+1)));
    }
}

// Propagate congruence through both addition and subtraction, including
// a negative exact operand represented by its unsigned residue.
proof fn combine(w:Word,a:int,b:int)
    requires result(w),w.left==a%18446744073709551616int,w.right==b%18446744073709551616int,
    ensures w.value==(a+signed(w.sub,b))%18446744073709551616int,
{
    let m=18446744073709551616int;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a,m);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(b,m);
    let q=a/m+signed(w.sub,b/m+w.flags[64]);
    assert(a+signed(w.sub,b)==m*q+w.value);
    lemma_fundamental_div_mod_converse(a+signed(w.sub,b),m,q,w.value as int);
}

proof fn advance(x:int,b:int,k:int)
    requires 0<=b<65536,0<=k<16,
    ensures x*prefix(b,k)==2*(x*prefix(b,k+1))
        +signed(k==15,if digit(b,k)==0 {0int} else {x}),
{
    extend(b,k);
    let u=prefix(b,k+1);
    let v=prefix(b,k);
    let d=signed(k==15,digit(b,k));
    assert(d==0 || d==1 || d== -1);
    assert(x*v==2*(x*u)+x*d) by(nonlinear_arith) requires v==2*u+d;
    assert(x*d==(if d==0 {0int} else if d==1 {x} else {-x})) by(nonlinear_arith)
        requires d==0 || d==1 || d== -1;
}

proof fn multiply(p:Path,s:Seq<int>,i:int,k:int)
    requires wiring(p,s),certified(p),0<=i<4,0<=k<16,
    ensures p.words[33*i+2*(15-k)+1].value==
        (lane(p.x,i as u64)*prefix(raw(p.y,(i as u64)^p.k),k))%18446744073709551616int,
    decreases 16-k,
{
    let m=18446744073709551616int;
    let x=lane(p.x,i as u64);
    let b=raw(p.y,(i as u64)^p.k);
    let at=33*i+2*(15-k);
    let u=x*prefix(b,k+1);
    let v=if digit(b,k)==0 {0int} else {x};
    assert(round(p,i,k));
    if k<15 {
        multiply(p,s,i,k+1);
        assert(at-1==33*i+2*(15-(k+1))+1);
    } else {assert(u==0);}
    assert(result(p.words[at]) && result(p.words[at+1]));
    combine(p.words[at],u,u);
    combine(p.words[at+1],2*u,v);
    advance(x,b,k);
}

proof fn add_term(p:Path,s:Seq<int>,i:int,a:int)
    requires wiring(p,s),certified(p),0<=i<4,
        (if i==0 {0u64} else {p.words[33*i-1].value})==a%18446744073709551616int,
    ensures p.words[33*i+32].value==(a+term(p,i as u64))%18446744073709551616int,
        -1073741824<=term(p,i as u64)<=1073741824,
{
    multiply(p,s,i,0);
    let x=lane(p.x,i as u64);
    let y=lane(p.y,(i as u64)^p.k);
    assert(radix(16)==65536) by(compute_only);
    assert(prefix(raw(p.y,(i as u64)^p.k),0)==y);
    assert(accumulate(p,i));
    assert(result(p.words[33*i+32]));
    combine(p.words[33*i+32],a,x*y);
    assert(-1073741824<=x*y<=1073741824) by(nonlinear_arith)
        requires -32768<=x<=32767,-32768<=y<=32767;
}

proof fn decode(t:u64,z:int)
    requires -4294967296<=z<=4294967296,t==z%18446744073709551616int,
    ensures t as i64 as int==z,
{
    let m=18446744073709551616int;
    let v=z as i64;
    assert((v as u64) as i64==v && (v as u64) as i128==
        if v>=0 {v as i128} else {(v as i128+18446744073709551616i128) as i128}) by(bit_vector);
    if z>=0 {lemma_fundamental_div_mod_converse(z,m,0,z);}
    else {lemma_fundamental_div_mod_converse(z,m,-1,z+m);}
}


pub open spec fn next(x:u64,y:u64,k:u64,c:bool,h:int,prev:u64,acc:u64)->Word {
    let i=(h/33) as u64;
    let j=h%33;
    if j==32 {
        let p=Path{x,y,k,conjugate:c,words:seq![]};
        canonical(acc,prev,negative(p,i))
    } else if j%2==0 {
        let v=if j==0 {0u64} else {prev};
        canonical(v,v,false)
    } else {
        let bit=digit(raw(y,i^k),15-j/2);
        let v=if bit==0 {0int} else {lane(x,i)%18446744073709551616int};
        canonical(prev,v as u64,j==1)
    }
}

// The preceding product word and preceding accumulator are always
// earlier in the stream. At a component boundary start a fresh product.
pub open spec fn word(x:u64,y:u64,k:u64,c:bool,h:int)->Word
    decreases h,
{
    let prev=if h>0 {word(x,y,k,c,h-1).value} else {0u64};
    let acc=if h>=33 && h%33==32 {word(x,y,k,c,h-33).value} else {0u64};
    next(x,y,k,c,h,prev,acc)
}

pub open spec fn build(x:u64,y:u64,k:u64,c:bool)->Path {
    Path{x,y,k,conjugate:c,words:Seq::new(132,|h:int|word(x,y,k,c,h))}
}

spec fn follows(p:Path,h:int)->bool {
    let prev=if h>0 {p.words[h-1].value} else {0u64};
    let acc=if h>=33 && h%33==32 {p.words[h-33].value} else {0u64};
    p.words[h]==next(p.x,p.y,p.k,p.conjugate,h,prev,acc)
}

proof fn built(p:Path,h:int)
    requires p==build(p.x,p.y,p.k,p.conjugate),0<=h<132,
    ensures follows(p,h),p.words[h]==canonical(p.words[h].left,p.words[h].right,p.words[h].sub),
{
    assert(p.words[h]==word(p.x,p.y,p.k,p.conjugate,h));
    if h>0 {assert(p.words[h-1]==word(p.x,p.y,p.k,p.conjugate,h-1));}
    if h>=33 {assert(p.words[h-33]==word(p.x,p.y,p.k,p.conjugate,h-33));}
}

proof fn build_round(p:Path,i:int,k:int)
    requires p==build(p.x,p.y,p.k,p.conjugate),0<=i<4,0<=k<16,
    ensures round(p,i,k),
{
    let at=33*i+2*(15-k);
    built(p,at);
    built(p,at+1);
    assert(at/33==i && (at+1)/33==i && (at+1)%33/2==15-k);
}

proof fn build_sum(p:Path,i:int)
    requires p==build(p.x,p.y,p.k,p.conjugate),0<=i<4,
    ensures accumulate(p,i),
{
    built(p,33*i+32);
}

proof fn decoded_path(p:Path,s:Seq<int>)
    requires wiring(p,s),certified(p),
    ensures p.words[131].value as i64 as int==component(p),
        p.words[131].value==component(p)%18446744073709551616int,
        -4294967296<=component(p)<=4294967296,
        p.k==0 && p.conjugate ==> component(p)==dot(p.x,p.y),
{
    add_term(p,s,0,0);
    add_term(p,s,1,term(p,0));
    add_term(p,s,2,term(p,0)+term(p,1));
    add_term(p,s,3,term(p,0)+term(p,1)+term(p,2));
    if p.k==0 && p.conjugate {
        let k=p.k;
        assert((0u64^k)==0 && (1u64^k)==1 && (2u64^k)==2 && (3u64^k)==3)
            by(bit_vector) requires k==0;
    }
    decode(p.words[131].value,component(p));
}

pub proof fn construct_path(x:u64,y:u64,k:u64,c:bool)
    requires k<4,
    ensures ({
        let p=build(x,y,k,c);
        let s=construct::word_table(p.words);
        &&& wiring(p,s) && shape(s)
        &&& p.words[131].value as i64 as int==component(p)
        &&& p.words[131].value==component(p)%18446744073709551616int
        &&& k==0 && c ==> component(p)==dot(x,y)
        &&& forall |h:int| 0<=h<132 ==> result(#[trigger] p.words[h])
    }),
{
    let p=build(x,y,k,c);
    assert forall |h:int| 0<=h<132 implies #[trigger] p.words[h]==
        canonical(p.words[h].left,p.words[h].right,p.words[h].sub) by {built(p,h);}
    construct::fill(p.words);
    assert forall |i:int,j:int| 0<=i<4 && 0<=j<16 implies #[trigger] round(p,i,j) by {
        build_round(p,i,j);
    }
    assert forall |i:int| 0<=i<4 implies #[trigger] accumulate(p,i) by {build_sum(p,i);}
    decoded_path(p,construct::word_table(p.words));
}

proof fn forced(p:Path,s:Seq<int>,h:int)
    requires wiring(p,s),0<=h<132,
        p.words[h]==canonical(p.words[h].left,p.words[h].right,p.words[h].sub),
    ensures follows(p,h),
{
    let i=h/33;
    let j=h%33;
    assert(h==33*i+j);
    if j==32 {
        assert(accumulate(p,i));
    } else {
        let k=15-j/2;
        assert(round(p,i,k));
        if j%2==0 {assert(h==33*i+2*(15-k));}
        else {assert(h==33*i+2*(15-k)+1);}
    }
}

proof fn same_prefix(p:Path,n:int)
    requires 0<=n<=132,forall |h:int| 0<=h<132 ==> #[trigger] follows(p,h),
    ensures forall |h:int| 0<=h<n ==> #[trigger] p.words[h]==word(p.x,p.y,p.k,p.conjugate,h),
    decreases n,
{
    if n>0 {
        let h=n-1;
        same_prefix(p,h);
        assert(follows(p,h));
        if h>0 {assert(p.words[h-1]==word(p.x,p.y,p.k,p.conjugate,h-1));}
        if h>=33 {assert(p.words[h-33]==word(p.x,p.y,p.k,p.conjugate,h-33));}
        assert(p.words[h]==word(p.x,p.y,p.k,p.conjugate,h));
    }
}

proof fn recover(p:Path,s:Seq<int>)
    requires shape(s),wiring(p,s),certified(p),
        forall |id:int| 0<=id<20 ==> #[trigger] correct(s,id),
    ensures p==build(p.x,p.y,p.k,p.conjugate),s==construct::word_table(p.words),
{
    construct::recover_words(p.words,s);
    assert forall |h:int| 0<=h<132 implies #[trigger] follows(p,h) by {forced(p,s,h);}
    same_prefix(p,132);
    assert(ext_equal(p.words,build(p.x,p.y,p.k,p.conjugate).words));
}

pub open spec fn bodies(t:Expected,i:int,x:u64,y:u64,k:u64,c:bool)->bool {
    let p=build(x,y,k,c);
    &&& k<4 && 0<=i && 2*i+1<t.rows@.len()
    &&& t.rows@[2*i].0@==call_text(t,2,bits(t,last(p),p.words[131].value,0))
    &&& t.rows@[2*i+1].0@==call_text(t,2,entries(t,construct::word_table(p.words),0))
}

pub proof fn characterize(t:Expected,m:Seq<u8>,n:usize,i:int,x:u64,y:u64,k:u64,c:bool)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,n),crate::text::canonical_text(t),
    ensures bodies(t,i,x,y,k,c) <==> (exists |p:Path,s:Seq<int>,r:u64|
        p.x==x && p.y==y && p.k==k && p.conjugate==c && #[trigger] pair(t,i,s,p,r)),
        bodies(t,i,x,y,k,c) ==> ({
            let p=build(x,y,k,c);
            pair(t,i,construct::word_table(p.words),p,p.words[131].value)
        }),
{
    if bodies(t,i,x,y,k,c) {
        construct_path(x,y,k,c);
        let p=build(x,y,k,c);
        assert(pair(t,i,construct::word_table(p.words),p,p.words[131].value));
    }
    if exists |p:Path,s:Seq<int>,r:u64|
        p.x==x && p.y==y && p.k==k && p.conjugate==c && #[trigger] pair(t,i,s,p,r) {
        let (p,s,r)=choose |p:Path,s:Seq<int>,r:u64|
            p.x==x && p.y==y && p.k==k && p.conjugate==c && #[trigger] pair(t,i,s,p,r);
        from_pair(t.source.0@,m,n,t,i,s,p,r);
    }
}

pub proof fn from_pair(target:Seq<u8>,mmb:Seq<u8>,n:usize,u:Expected,row:int,s:Seq<int>,
    p:Path,t:u64)
    requires crate::checked(target,mmb,n),u.source.0@==target,
        crate::reference::established(crate::GENESIS@),
        crate::text::canonical_text(u),pair(u,row,s,p,t),
    ensures n==u.rows@.len(),p.k<4,t==p.words[131].value,
        t==checked_output(target,mmb,n,row),
        p==build(p.x,p.y,p.k,p.conjugate),s==construct::word_table(p.words),
        bodies(u,row,p.x,p.y,p.k,p.conjugate),
        t as i64 as int==component(p),t==component(p)%18446744073709551616int,
        -4294967296<=component(p)<=4294967296,
        p.k==0 && p.conjugate ==> component(p)==dot(p.x,p.y),
        forall |i:int| 0<=i<132 ==> result(#[trigger] p.words[i]),
{
    let (v,d)=open_sound(target,mmb,n,u,row,s);
    assert forall |i:int| 0<=i<132 implies
        result(#[trigger] p.words[i]) && valid_word(p.words[i]) by {
        assert(uses(p.words[i],s));
        checked_word(p.words[i],s);
        exact_word(p.words[i]);
    }
    assert(certified(p));
    decoded_path(p,s);
    assert(uses(p.words[131],s));
    close_witness(v,d,u,2*row,last(p),t);
    recover(p,s);
}

// Expand the requested component independently of the XOR lane routing.
// Conjugation negates the three left vector components after widening.
pub open spec fn hamilton(x:u64,y:u64,k:u64,c:bool)->int {
    let a=lane(x,0);
    let b=signed(c,lane(x,1));
    let e=signed(c,lane(x,2));
    let f=signed(c,lane(x,3));
    let r=lane(y,0);
    let s=lane(y,1);
    let u=lane(y,2);
    let v=lane(y,3);
    if k==0 {a*r-b*s-e*u-f*v}
    else if k==1 {a*s+b*r+e*v-f*u}
    else if k==2 {a*u-b*v+e*r+f*s}
    else {a*v+b*u-e*s+f*r}
}

proof fn factor_sign(a:int,b:int,c:bool)
    ensures signed(c,a)*b==signed(c,a*b),
{
    assert((-a)*b== -(a*b)) by(nonlinear_arith);
}

proof fn component_signs(p:Path)
    requires p.k<4,
    ensures component(p)==hamilton(p.x,p.y,p.k,p.conjugate),
{
    let k=p.k;
    factor_sign(lane(p.x,1),lane(p.y,1u64^k),p.conjugate);
    factor_sign(lane(p.x,2),lane(p.y,2u64^k),p.conjugate);
    factor_sign(lane(p.x,3),lane(p.y,3u64^k),p.conjugate);
    if k==0 {
        assert(0u64^k==0 && 1u64^k==1 && 2u64^k==2 && 3u64^k==3)
            by(bit_vector) requires k==0;
    } else if k==1 {
        assert(0u64^k==1 && 1u64^k==0 && 2u64^k==3 && 3u64^k==2)
            by(bit_vector) requires k==1;
    } else if k==2 {
        assert(0u64^k==2 && 1u64^k==3 && 2u64^k==0 && 3u64^k==1)
            by(bit_vector) requires k==2;
    } else {
        assert(0u64^k==3 && 1u64^k==2 && 2u64^k==1 && 3u64^k==0)
            by(bit_vector) requires k==3;
    }
}

// Recompute from the declared MM0 column selectors. Only inputs to
// next are used here, never the value or flags of its canonical word.
pub open spec fn replay_word_at(d:Seq<Definition>,x:u64,y:u64,k:u64,c:bool,h:int)->Word
    decreases h,
{
    let prev=if h>0 {replay_word_at(d,x,y,k,c,h-1).value} else {0u64};
    let acc=if h>=33 && h%33==32 {replay_word_at(d,x,y,k,c,h-33).value} else {0u64};
    let w=next(x,y,k,c,h,prev,acc);
    construct::replay_word(d,w.left,w.right,w.sub)
}

proof fn word_matches(t:Expected,d:Seq<Definition>,x:u64,y:u64,k:u64,c:bool,h:int)
    requires fixed_library(t,d),0<=h<132,k<4,
    ensures replay_word_at(d,x,y,k,c,h)==word(x,y,k,c,h),
    decreases h,
{
    if h>0 {word_matches(t,d,x,y,k,c,h-1);}
    if h>=33 && h%33==32 {word_matches(t,d,x,y,k,c,h-33);}
    let w=word(x,y,k,c,h);
    construct::replay_columns(t,d,w.left,w.right,w.sub);
    built(build(x,y,k,c),h);
}

pub open spec fn replay(d:Seq<Definition>,x:u64,y:u64,k:u64,c:bool)->Path {
    Path{x,y,k,conjugate:c,words:Seq::new(132,|h:int|replay_word_at(d,x,y,k,c,h))}
}

pub open spec fn replay_table(d:Seq<Definition>,p:Path)->Seq<int> {
    Seq::new(20,|j:int|if exists |i:int| 0<=i<p.words.len() && visits(#[trigger] p.words[i],j)
        {construct::replay_entry(d,j)} else {-1int})
}

proof fn replay_matches(t:Expected,d:Seq<Definition>,x:u64,y:u64,k:u64,c:bool)
    requires fixed_library(t,d),k<4,
    ensures replay(d,x,y,k,c)==build(x,y,k,c),
        replay_table(d,replay(d,x,y,k,c))==construct::word_table(build(x,y,k,c).words),
{
    let p=replay(d,x,y,k,c);
    let b=build(x,y,k,c);
    assert forall |i:int| 0<=i<132 implies #[trigger] p.words[i]==b.words[i] by {
        word_matches(t,d,x,y,k,c,i);
    }
    assert(ext_equal(p.words,b.words));
    let s=replay_table(d,p);
    let a=construct::word_table(b.words);
    assert forall |j:int| 0<=j<20 implies #[trigger] s[j]==a[j] by {
        construct::entry_matches(t,d,j);
    }
    assert(ext_equal(s,a));
}

// The third slot of dot is an unused literal, even when an earlier row
// would resolve to zero. For spin and mulq it selects a real component.
pub open spec fn allowed(op:u64,refs:u64,k:u64)->bool {
    if op==9 {refs<4 && k==0} else {(op==10 || op==33) && refs<8 && k<4}
}

pub open spec fn original(op:u64,x:u64,y:u64,k:u64)->int {
    if op==9 {dot(x,y)} else {hamilton(x,y,k,op==10)}
}

pub proof fn component_routes(t:Expected,d:Seq<Definition>,op:u64,refs:u64,x:u64,y:u64,k:u64)
    ->(r:([usize;64],[bool;20]))
    requires fixed_library(t,d),allowed(op,refs,k),
    ensures ({
        let p=replay(d,x,y,k,op!=33);
        let v=last(p);
        let s=replay_table(d,p);
        &&& p==build(x,y,k,op!=33) && s==construct::word_table(p.words)
        &&& routed(d,v,s,r.0,r.1)
        &&& answer(v) as i64 as int==original(op,x,y,k)
        &&& forall |u:Expected| #[trigger] construct::row_matches(u,0,v,s) ==>
            bodies(u,0,x,y,k,op!=33) && pair(u,0,s,p,answer(v))
    }),
{
    construct_path(x,y,k,op!=33);
    replay_matches(t,d,x,y,k,op!=33);
    let p=replay(d,x,y,k,op!=33);
    let s=replay_table(d,p);
    component_signs(p);
    assert forall |j:int| 0<=j<20 && #[trigger] s[j]>=0 implies s[j]==construct::replay_entry(d,j) by {}
    assert(uses(p.words[131],s));
    last_routes(t,d,last(p),s)
}

pub proof fn replay_checked(t:Expected,m:Seq<u8>,row:int,op:u64,refs:u64,x:u64,y:u64,k:u64)
    -> (d:Seq<Definition>)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,t.rows@.len() as usize),crate::text::canonical_text(t),
        crate::reference::verified_prefix(t,m),allowed(op,refs,k),
    ensures fixed_library(t,d),({
        let p=replay(d,x,y,k,op!=33);
        let s=replay_table(d,p);
        let v=p.words[131].value;
        &&& p==build(x,y,k,op!=33) && wiring(p,s) && shape(s)
        &&& v as i64 as int==original(op,x,y,k)
        &&& v==original(op,x,y,k)%18446744073709551616int
        &&& bodies(t,row,x,y,k,op!=33) <==> pair(t,row,s,p,v)
        &&& forall |q:Path,a:Seq<int>,u:u64| q.x==x && q.y==y && q.k==k && q.conjugate==(op!=33)
            && #[trigger] pair(t,row,a,q,u) ==> ({
                &&& q==p && a==s && u==v
                &&& u==checked_output(t.source.0@,m,t.rows@.len() as usize,row)
                &&& -4294967296<=original(op,x,y,k)<=4294967296
            })
    }),
{
    let d=choose |d:Seq<Definition>| #[trigger] fixed_library(t,d);
    let c=op!=33;
    let p=replay(d,x,y,k,c);
    let s=replay_table(d,p);
    let v=p.words[131].value;
    replay_matches(t,d,x,y,k,c);
    construct_path(x,y,k,c);
    component_signs(p);
    assert(component(p)==original(op,x,y,k));
    characterize(t,m,t.rows@.len() as usize,row,x,y,k,c);
    if pair(t,row,s,p,v) {
        from_pair(t.source.0@,m,t.rows@.len() as usize,t,row,s,p,v);
    }
    assert forall |q:Path,a:Seq<int>,u:u64| q.x==x && q.y==y && q.k==k && q.conjugate==c
        && #[trigger] pair(t,row,a,q,u) implies ({
            &&& q==p && a==s && u==v
            &&& u==checked_output(t.source.0@,m,t.rows@.len() as usize,row)
            &&& -4294967296<=original(op,x,y,k)<=4294967296
        }) by {
        from_pair(t.source.0@,m,t.rows@.len() as usize,t,row,a,q,u);
    }
    d
}

}
