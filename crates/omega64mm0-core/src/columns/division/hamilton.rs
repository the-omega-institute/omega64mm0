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
}
