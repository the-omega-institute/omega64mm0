//! Residues modulo 3, 4 and 5 reconstructed by a shared 64-column table.
use super::*;
use super::construct::{replay_word,replay_columns};

verus! {
// CRT uses four strict bounds, then 3, 3 and 4 additions.
// The quotients are the left operands of the three doublings.
pub open spec fn crt_wire(w:Seq<Word>,x:u64,y:u64,z:u64,s:Seq<int>)->bool {
    &&& w.len()==14
    &&& forall |i:int| 0<=i<14 ==> ({
        let a=#[trigger] w[i];
        &&& uses(a,s)
        &&& a.sub==(i<4) && a.flags[64]==if i<4 {1int} else {0int}
    })
    &&& forall |j:int| 0<=j<20 && #[trigger] s[j]>=0 ==>
        exists |i:int| 0<=i<14 && visits(#[trigger] w[i],j)
    &&& w[0].left==x && w[0].right==3
    &&& w[1].left==y && w[1].right==4
    &&& w[2].left==z && w[2].right==5
    &&& w[3].left==w[13].value && w[3].right==60
    &&& w[4].left==w[4].right
    &&& w[5].left==w[4].value && w[5].right==w[4].left
    &&& w[6].left==w[5].value && w[6].right==x
    &&& w[7].left==w[7].right
    &&& w[8].left==w[7].value && w[8].right==w[7].value
    &&& w[9].left==w[8].value && w[9].right==y
    &&& w[10].left==w[10].right
    &&& w[11].left==w[10].value && w[11].right==w[10].value
    &&& w[12].left==w[11].value && w[12].right==w[10].left
    &&& w[13].left==w[12].value && w[13].right==z
    &&& w[6].value==w[13].value && w[9].value==w[13].value
}

// The sum reader only inspects after when quotient is false.
pub open spec fn crt_last(w:Seq<Word>)->Request {
    Request{x:0,positive:false,quotient:false,gx:seq![],gy:seq![],
        before:w[13],after:w[13],work:Run{n:0,y:0,q:0,r:seq![],sub:seq![]}}
}

pub open spec fn crt_pair(u:Expected,row:int,s:Seq<int>,w:Seq<Word>,x:u64,y:u64,z:u64,t:u64)->bool {
    &&& 0<=row && sound(u,2*row+1,s) && crt_wire(w,x,y,z,s)
    &&& u.rows@[2*row].0@==call_text(u,2,bits(u,crt_last(w),t,0))
}

pub open spec fn residues(t:int,x:u64,y:u64,z:u64)->bool {
    0<=t<60 && t%3==x && t%4==y && t%5==z
}

pub proof fn crt_formula(x:u64,y:u64,z:u64)
    requires x<3,y<4,z<5,
    ensures residues((40*x+45*y+36*z)%60,x,y,z),
{}

// 40+45+36 = 1+2*60. Substituting the three reconstructions
// gives the quotient of the weighted sum without a case split.
proof fn reconstruct(t:int,x:u64,y:u64,z:u64,a:int,b:int,c:int)
    requires 0<=t<60,t==3*a+x,t==4*b+y,t==5*c+z,
    ensures t==(40*x+45*y+36*z)%60,
{
    let q=2*t-2*a-3*b-3*c;
    assert(40*x+45*y+36*z==60*q+t);
    lemma_fundamental_div_mod_converse(40*x+45*y+36*z,60,q,t);
}

pub proof fn crt_unique(a:int,b:int,x:u64,y:u64,z:u64)
    requires residues(a,x,y,z),residues(b,x,y,z),
    ensures a==b,
{
    reconstruct(a,x,y,z,a/3,a/4,a/5);
    reconstruct(b,x,y,z,b/3,b/4,b/5);
}

proof fn crt_words(w:Seq<Word>,x:u64,y:u64,z:u64,s:Seq<int>)
    requires crt_wire(w,x,y,z,s),forall |i:int| 0<=i<14 ==> result(#[trigger] w[i]),
    ensures x<3,y<4,z<5,w[13].value<60,w[13].value==3*w[4].left+x,
        w[13].value==4*w[7].left+y,w[13].value==5*w[10].left+z,
{
    assert(w[6].value==3*w[4].left+x);
    assert(w[9].value==4*w[7].left+y);
    assert(w[13].value==5*w[10].left+z);
}

pub open spec fn build(x:u64,y:u64,z:u64)->Seq<Word> {
    let t=(40*x+45*y+36*z)%60;
    let a=(t/3) as u64;
    let b=(t/4) as u64;
    let c=(t/5) as u64;
    seq![
        canonical(x,3,true), canonical(y,4,true), canonical(z,5,true), canonical(t as u64,60,true),
        canonical(a,a,false), canonical((2*a) as u64,a,false), canonical((3*a) as u64,x,false),
        canonical(b,b,false), canonical((2*b) as u64,(2*b) as u64,false), canonical((4*b) as u64,y,false),
        canonical(c,c,false), canonical((2*c) as u64,(2*c) as u64,false),
        canonical((4*c) as u64,c,false), canonical((5*c) as u64,z,false),
    ]
}

proof fn step_input(x:u64,y:u64,z:u64,i:int)
    requires x<3,y<4,z<5,0<=i<14,
    ensures ({
        let a=build(x,y,z)[i];
        &&& a==canonical(a.left,a.right,a.sub)
        &&& a.sub==(i<4)
        &&& if i<4 {a.left<a.right} else {a.left+a.right<60}
    }),
{
    crt_formula(x,y,z);
    let t=(40*x+45*y+36*z)%60;
    assert(t==3*(t/3)+x && t==4*(t/4)+y && t==5*(t/5)+z);
    assert(i==0 || i==1 || i==2 || i==3 || i==4 || i==5 || i==6
        || i==7 || i==8 || i==9 || i==10 || i==11 || i==12 || i==13);
}

proof fn prove_slots(w:Seq<Word>,x:u64,y:u64,z:u64)
    requires x<3,y<4,z<5,w.len()==14,
        forall |i:int| 0<=i<14 ==> #[trigger] w[i]==build(x,y,z)[i],
    ensures ({
        let s=construct::word_table(w);
        &&& shape(s)
        &&& forall |i:int| 0<=i<14 ==> ({
            let a=#[trigger] w[i];
            &&& uses(a,s) && result(a)
            &&& a.sub==(i<4) && a.flags[64]==if i<4 {1int} else {0int}
        })
        &&& forall |id:int| 0<=id<20 && #[trigger] s[id]>=0 ==>
            exists |i:int| 0<=i<14 && visits(#[trigger] w[i],id)
    }),
{
    assert forall |i:int| 0<=i<w.len() implies
        #[trigger] w[i]==canonical(w[i].left,w[i].right,w[i].sub) by {step_input(x,y,z,i);}
    construct::fill(w);
    assert forall |i:int| 0<=i<14 implies ({
        let a=#[trigger] w[i];
        &&& uses(a,construct::word_table(w)) && result(a)
        &&& a.sub==(i<4) && a.flags[64]==if i<4 {1int} else {0int}
    }) by {
        step_input(x,y,z,i);
        assert(0<=w[i].flags[64]<2);
    }
}

proof fn joined_values(w:Seq<Word>,x:u64,y:u64,z:u64)
    requires x<3,y<4,z<5,w==build(x,y,z),
        forall |i:int| 0<=i<14 ==> result(#[trigger] w[i]),
    ensures residues(w[13].value as int,x,y,z),w[3].left==w[13].value,
        w[6].value==w[13].value,w[9].value==w[13].value,
        w[4].value==w[5].left,w[5].value==w[6].left,
        w[7].value==w[8].left,w[8].value==w[9].left,
        w[10].value==w[11].left,w[11].value==w[12].left,w[12].value==w[13].left,
{
    crt_formula(x,y,z);
    let t=(40*x+45*y+36*z)%60;
    assert(t==3*(t/3)+x && t==4*(t/4)+y && t==5*(t/5)+z);
    assert(w[4].value==2*(t/3) && w[5].value==3*(t/3));
    assert(w[7].value==2*(t/4) && w[8].value==4*(t/4));
    assert(w[10].value==2*(t/5) && w[11].value==4*(t/5) && w[12].value==5*(t/5));
    assert(w[6].value==t && w[9].value==t && w[13].value==t);
}

// These input positions depend only on the construction. Keep the
// fourteen canonical arithmetic expansions out of the table proof.
proof fn input_positions(w:Seq<Word>,x:u64,y:u64,z:u64)
    requires w==build(x,y,z),
    ensures w[0].left==x,w[0].right==3,w[1].left==y,w[1].right==4,
        w[2].left==z,w[2].right==5,w[3].right==60,
        w[4].left==w[4].right,w[5].right==w[4].left,w[6].right==x,
        w[7].left==w[7].right,w[8].left==w[8].right,w[9].right==y,
        w[10].left==w[10].right,w[11].left==w[11].right,
        w[12].right==w[10].left,w[13].right==z,
{}

proof fn connect_slots(w:Seq<Word>,s:Seq<int>,x:u64,y:u64,z:u64)
    requires x<3,y<4,z<5,w==build(x,y,z),w.len()==14,
        forall |i:int| 0<=i<14 ==> ({
            let a=#[trigger] w[i];
            &&& uses(a,s) && result(a)
            &&& a.sub==(i<4) && a.flags[64]==if i<4 {1int} else {0int}
        }),
        forall |id:int| 0<=id<20 && #[trigger] s[id]>=0 ==>
            exists |i:int| 0<=i<14 && visits(#[trigger] w[i],id),
    ensures crt_wire(w,x,y,z,s),residues(w[13].value as int,x,y,z),
{
    hide(build);
    input_positions(w,x,y,z);
    joined_values(w,x,y,z);
}

proof fn length(x:u64,y:u64,z:u64)
    ensures build(x,y,z).len()==14,
{
    hide(canonical);
}

pub proof fn construct_path(x:u64,y:u64,z:u64)
    requires x<3,y<4,z<5,
    ensures ({
        let w=build(x,y,z);
        &&& crt_wire(w,x,y,z,construct::word_table(w)) && shape(construct::word_table(w))
        &&& residues(w[13].value as int,x,y,z)
        &&& forall |i:int| 0<=i<14 ==> result(#[trigger] w[i])
    }),
{
    hide(build);
    length(x,y,z);
    let w=build(x,y,z);
    prove_slots(w,x,y,z);
    connect_slots(w,construct::word_table(w),x,y,z);
}

proof fn recover(w:Seq<Word>,x:u64,y:u64,z:u64,s:Seq<int>)
    requires shape(s),crt_wire(w,x,y,z,s),
        forall |id:int| 0<=id<20 ==> #[trigger] correct(s,id),
        forall |i:int| 0<=i<14 ==> result(#[trigger] w[i]),
        w[13].value==(40*x+45*y+36*z)%60,
    ensures w==build(x,y,z),s==construct::word_table(w),
{
    crt_words(w,x,y,z,s);
    construct::recover_words(w,s);
    let t=w[13].value as int;
    assert(w[4].left==t/3 && w[7].left==t/4 && w[10].left==t/5);
    let b=build(x,y,z);
    assert(w[0]==b[0] && w[1]==b[1] && w[2]==b[2] && w[3]==b[3]);
    assert(w[4]==b[4] && w[5]==b[5] && w[6]==b[6]);
    assert(w[7]==b[7] && w[8]==b[8] && w[9]==b[9]);
    assert(w[10]==b[10] && w[11]==b[11] && w[12]==b[12] && w[13]==b[13]);
    assert(ext_equal(w,seq![w[0],w[1],w[2],w[3],w[4],w[5],w[6],w[7],w[8],w[9],w[10],w[11],w[12],w[13]]));
}

pub open spec fn bodies(t:Expected,i:int,x:u64,y:u64,z:u64)->bool {
    let w=build(x,y,z);
    &&& x<3 && y<4 && z<5 && 0<=i && 2*i+1<t.rows@.len()
    &&& t.rows@[2*i].0@==call_text(t,2,bits(t,crt_last(w),w[13].value,0))
    &&& t.rows@[2*i+1].0@==call_text(t,2,entries(t,construct::word_table(w),0))
}

pub proof fn characterize(t:Expected,m:Seq<u8>,n:usize,i:int,x:u64,y:u64,z:u64)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,n),crate::text::canonical_text(t),
    ensures bodies(t,i,x,y,z) <==> (exists |w:Seq<Word>,s:Seq<int>,r:u64|
        #[trigger] crt_pair(t,i,s,w,x,y,z,r)),
        bodies(t,i,x,y,z) ==> ({
            let w=build(x,y,z);
            crt_pair(t,i,construct::word_table(w),w,x,y,z,w[13].value)
        }),
{
    if bodies(t,i,x,y,z) {
        construct_path(x,y,z);
        let w=build(x,y,z);
        assert(crt_pair(t,i,construct::word_table(w),w,x,y,z,w[13].value));
    }
    if exists |w:Seq<Word>,s:Seq<int>,r:u64| #[trigger] crt_pair(t,i,s,w,x,y,z,r) {
        let (w,s,r)=choose |w:Seq<Word>,s:Seq<int>,r:u64| #[trigger] crt_pair(t,i,s,w,x,y,z,r);
        from_crt(t.source.0@,m,n,t,i,s,w,x,y,z,r);
    }
}

pub proof fn from_crt(target:Seq<u8>,mmb:Seq<u8>,n:usize,u:Expected,row:int,s:Seq<int>,
    w:Seq<Word>,x:u64,y:u64,z:u64,t:u64)
    requires crate::checked(target,mmb,n),u.source.0@==target,
        crate::reference::established(crate::GENESIS@),
        crate::text::canonical_text(u),crt_pair(u,row,s,w,x,y,z,t),
    ensures n==u.rows@.len(),x<3,y<4,z<5,residues(t as int,x,y,z),
        t==w[13].value,t==3*w[4].left+x,t==4*w[7].left+y,t==5*w[10].left+z,
        t==(40*x+45*y+36*z)%60,t==checked_output(target,mmb,n,row),
        w==build(x,y,z),s==construct::word_table(w),bodies(u,row,x,y,z),
        forall |i:int| 0<=i<14 ==> result(#[trigger] w[i]),
{
    let (v,d)=open_sound(target,mmb,n,u,row,s);
    assert forall |i:int| 0<=i<14 implies result(#[trigger] w[i]) && valid_word(w[i]) by {
        assert(uses(w[i],s));
        checked_word(w[i],s);
        exact_word(w[i]);
    }
    close_witness(v,d,u,2*row,crt_last(w),t);
    assert(t==w[13].value);
    crt_words(w,x,y,z,s);
    reconstruct(t as int,x,y,z,w[4].left as int,w[7].left as int,w[10].left as int);
    crt_formula(x,y,z);
    recover(w,x,y,z,s);
}

// Starting at the three original residues, advance one lagging row
// at a time. Only the final fourteen words are on the certificate.
// The construction below needs no proposed quotient or result.
pub struct Progress {
    pub a:u64, pub b:u64, pub c:u64,
    pub qa:u64, pub qb:u64, pub qc:u64,
}

#[verifier::opaque]
spec fn less(d:Seq<Definition>,x:u64,y:u64)->bool {
    replay_word(d,x,y,true).flags[64]==1
}

#[verifier::opaque]
spec fn plus(d:Seq<Definition>,x:u64,y:u64)->u64 {
    replay_word(d,x,y,false).value
}

spec fn advance(d:Seq<Definition>,p:Progress)->Progress {
    if less(d,p.a,p.b) {
        Progress{a:plus(d,p.a,3),qa:plus(d,p.qa,1),..p}
    } else if less(d,p.b,p.c) {
        Progress{b:plus(d,p.b,4),qb:plus(d,p.qb,1),..p}
    } else if less(d,p.c,p.a) {
        Progress{c:plus(d,p.c,5),qc:plus(d,p.qc,1),..p}
    } else {p}
}

#[verifier::opaque]
pub closed spec fn walk(d:Seq<Definition>,x:u64,y:u64,z:u64,n:nat)->Progress
    decreases n,
{
    if n==0 {Progress{a:x,b:y,c:z,qa:0,qb:0,qc:0}}
    else {advance(d,walk(d,x,y,z,(n-1) as nat))}
}

proof fn compare(t:Expected,d:Seq<Definition>,x:u64,y:u64)
    requires fixed_library(t,d),
    ensures less(d,x,y)==(x<y),
{
    reveal(less);
    replay_columns(t,d,x,y,true);
    all_inputs(x,y,true);
}

proof fn increase(t:Expected,d:Seq<Definition>,x:u64,y:u64)
    requires fixed_library(t,d),x+y<18446744073709551616int,
    ensures plus(d,x,y)==x+y,
{
    reveal(plus);
    replay_columns(t,d,x,y,false);
    all_inputs(x,y,false);
}

// A common upper bound in the three residue classes cannot be crossed.
// Every step before equality consumes exactly one quotient unit.
spec fn bounded(p:Progress,x:u64,y:u64,z:u64,h:int,n:nat)->bool {
    &&& p.a==3*p.qa+x && p.b==4*p.qb+y && p.c==5*p.qc+z
    &&& p.qa<=h/3 && p.qb<=h/4 && p.qc<=h/5
    &&& p.a<=h && p.b<=h && p.c<=h
    &&& p.qa+p.qb+p.qc<=n
    &&& p.qa+p.qb+p.qc<n ==> p.a==p.b && p.b==p.c
}

proof fn progress(t:Expected,d:Seq<Definition>,x:u64,y:u64,z:u64,h:int,n:nat)
    requires fixed_library(t,d),residues(h,x,y,z),
    ensures bounded(walk(d,x,y,z,n),x,y,z,h,n),
    decreases n,
{
    reveal(walk);
    if n>0 {
        progress(t,d,x,y,z,h,(n-1) as nat);
        let p=walk(d,x,y,z,(n-1) as nat);
        assert(h==3*(h/3)+x && h==4*(h/4)+y && h==5*(h/5)+z);
        compare(t,d,p.a,p.b);
        compare(t,d,p.b,p.c);
        compare(t,d,p.c,p.a);
        if p.a<p.b {
            increase(t,d,p.a,3);
            increase(t,d,p.qa,1);
            assert(p.a+3<=h);
        } else if p.b<p.c {
            increase(t,d,p.b,4);
            increase(t,d,p.qb,1);
            assert(p.b+4<=h);
        } else if p.c<p.a {
            increase(t,d,p.c,5);
            increase(t,d,p.qc,1);
            assert(p.c+5<=h);
        } else {
            assert(p.a==p.b && p.b==p.c);
        }
        assert(walk(d,x,y,z,n)==advance(d,p));
    }
}

pub proof fn first_match(t:Expected,d:Seq<Definition>,x:u64,y:u64,z:u64,h:int,n:nat)
    requires fixed_library(t,d),residues(h,x,y,z),
    ensures ({
        let p=walk(d,x,y,z,n);
        &&& (p.a==p.b && p.b==p.c) <==> (h/3+h/4+h/5<=n)
        &&& (p.a==p.b && p.b==p.c) ==> p.a==h && p.qa==h/3 && p.qb==h/4 && p.qc==h/5
        &&& h/3+h/4+h/5<=44
    }),
{
    progress(t,d,x,y,z,h,n);
    let p=walk(d,x,y,z,n);
    assert(p.qa<=h/3 && p.qb<=h/4 && p.qc<=h/5);
    if p.a==p.b && p.b==p.c {
        reconstruct(p.a as int,x,y,z,p.qa as int,p.qb as int,p.qc as int);
        reconstruct(h,x,y,z,h/3,h/4,h/5);
        assert(p.a==h);
        assert(p.qa==h/3 && p.qb==h/4 && p.qc==h/5);
    }
}

pub proof fn tight(t:Expected,d:Seq<Definition>)
    requires fixed_library(t,d),
    ensures ({
        let p=walk(d,2,3,4,43);
        let q=walk(d,2,3,4,44);
        &&& !(p.a==p.b && p.b==p.c)
        &&& q.a==59 && q.b==59 && q.c==59
    }),
{
    first_match(t,d,2,3,4,59,43);
    first_match(t,d,2,3,4,59,44);
}

#[verifier::opaque]
spec fn read_word(d:Seq<Definition>,x:u64,y:u64,sub:bool)->Word {
    replay_word(d,x,y,sub)
}

// Read all four guards and each addition by its selected MM0 columns.
// The last two reconstructions consume y and z in their original slots.
#[verifier::opaque]
pub closed spec fn replay(d:Seq<Definition>,x:u64,y:u64,z:u64)->Option<Seq<Word>> {
    let p=walk(d,x,y,z,44);
    if !less(d,x,3) || !less(d,y,4) || !less(d,z,5)
        || p.a!=p.b || p.b!=p.c || !less(d,p.a,60) {None} else {
        let a2=read_word(d,p.qa,p.qa,false);
        let a3=read_word(d,a2.value,p.qa,false);
        let b2=read_word(d,p.qb,p.qb,false);
        let b4=read_word(d,b2.value,b2.value,false);
        let c2=read_word(d,p.qc,p.qc,false);
        let c4=read_word(d,c2.value,c2.value,false);
        let c5=read_word(d,c4.value,p.qc,false);
        Some(seq![
            read_word(d,x,3,true),read_word(d,y,4,true),
            read_word(d,z,5,true),read_word(d,p.a,60,true),
            a2,a3,read_word(d,a3.value,x,false),
            b2,b4,read_word(d,b4.value,y,false),
            c2,c4,c5,read_word(d,c5.value,z,false),
        ])
    }
}

pub proof fn replay_matches(t:Expected,d:Seq<Definition>,x:u64,y:u64,z:u64)
    requires fixed_library(t,d),
    ensures replay(d,x,y,z)==if x<3 && y<4 && z<5 {Some(build(x,y,z))} else {None},
{
    hide(build);
    reveal(replay);
    compare(t,d,x,3);
    compare(t,d,y,4);
    compare(t,d,z,5);
    if x<3 && y<4 && z<5 {
        crt_formula(x,y,z);
        let h=(40*x+45*y+36*z)%60;
        first_match(t,d,x,y,z,h,44);
        let p=walk(d,x,y,z,44);
        compare(t,d,p.a,60);
        let w=build(x,y,z);
        assert(p.a==h && p.b==h && p.c==h);
        assert(p.qa==h/3 && p.qb==h/4 && p.qc==h/5);
        assert forall |i:int| 0<=i<14 implies
            #[trigger] w[i]==read_word(d,w[i].left,w[i].right,w[i].sub) by {
            step_input(x,y,z,i);
            reveal(read_word);
            replay_columns(t,d,w[i].left,w[i].right,w[i].sub);
        }
        construct_path(x,y,z);
        crt_words(w,x,y,z,construct::word_table(w));
        crt_unique(w[13].value as int,h,x,y,z);
        assert(w[4].left==p.qa && w[7].left==p.qb && w[10].left==p.qc);
        assert(w[3].left==p.a);
        let r=replay(d,x,y,z);
        assert(r.is_some());
        let v=r.unwrap();
        assert(v[0]==w[0] && v[1]==w[1] && v[2]==w[2] && v[3]==w[3]);
        assert(v[4]==w[4] && v[5]==w[5] && v[6]==w[6]);
        assert(v[7]==w[7] && v[8]==w[8] && v[9]==w[9]);
        assert(v[10]==w[10] && v[11]==w[11] && v[12]==w[12] && v[13]==w[13]);
        assert(ext_equal(w,v));
    }
}

pub open spec fn replay_table(d:Seq<Definition>,w:Seq<Word>)->Seq<int> {
    Seq::new(20,|j:int| if exists |i:int| 0<=i<w.len() && visits(#[trigger] w[i],j)
        {construct::replay_entry(d,j)} else {-1int})
}

proof fn table_matches(t:Expected,d:Seq<Definition>,w:Seq<Word>)
    requires fixed_library(t,d),
    ensures replay_table(d,w)==construct::word_table(w),
{
    let s=replay_table(d,w);
    assert forall |j:int| 0<=j<20 implies #[trigger] s[j]==construct::word_table(w)[j] by {
        construct::entry_matches(t,d,j);
    }
    assert(ext_equal(s,construct::word_table(w)));
}

pub open spec fn replay_bodies(t:Expected,d:Seq<Definition>,i:int,x:u64,y:u64,z:u64)->bool {
    match replay(d,x,y,z) {
        None=>false,
        Some(w)=>construct::row_matches(t,i,crt_last(w),replay_table(d,w)),
    }
}

pub proof fn crt_routes(t:Expected,d:Seq<Definition>,refs:u64,x:u64,y:u64,z:u64)
    ->(r:([usize;64],[bool;20]))
    requires fixed_library(t,d),refs<8,x<3,y<4,z<5,
    ensures ({
        let w=build(x,y,z);
        let v=crt_last(w);
        let s=construct::word_table(w);
        &&& routed(d,v,s,r.0,r.1)
        &&& residues(answer(v) as int,x,y,z)
        &&& forall |u:Expected| #[trigger] construct::row_matches(u,0,v,s) ==>
            replay_bodies(u,d,0,x,y,z) && crt_pair(u,0,s,w,x,y,z,answer(v))
    }),
{
    construct_path(x,y,z);
    replay_matches(t,d,x,y,z);
    let w=build(x,y,z);
    let s=construct::word_table(w);
    table_matches(t,d,w);
    assert forall |j:int| 0<=j<20 && #[trigger] s[j]>=0 implies s[j]==construct::replay_entry(d,j) by {
        assert(s[j]==replay_table(d,w)[j]);
    }
    assert(uses(w[13],s));
    last_routes(t,d,crt_last(w),s)
}

// The caller still binds the two labels and the three original slots.
// Neither a guessed common value nor any proposed quotient is an input.
pub proof fn replay_checked(t:Expected,m:Seq<u8>,i:int,x:u64,y:u64,z:u64)
    -> (d:Seq<Definition>)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,t.rows@.len() as usize),crate::text::canonical_text(t),
        crate::reference::verified_prefix(t,m),
    ensures fixed_library(t,d),
        replay(d,x,y,z).is_some()==(x<3 && y<4 && z<5),
        replay_bodies(t,d,i,x,y,z) <==> bodies(t,i,x,y,z),
        replay_bodies(t,d,i,x,y,z) <==> (exists |w:Seq<Word>,s:Seq<int>,r:u64|
            #[trigger] crt_pair(t,i,s,w,x,y,z,r)),
        replay_bodies(t,d,i,x,y,z) ==> ({
            let w=replay(d,x,y,z).unwrap();
            &&& crt_pair(t,i,replay_table(d,w),w,x,y,z,w[13].value)
            &&& residues(w[13].value as int,x,y,z)
            &&& w[13].value==checked_output(t.source.0@,m,t.rows@.len() as usize,i)
            &&& forall |k:int| 0<=k<14 ==> result(#[trigger] w[k])
        }),
        forall |w:Seq<Word>,s:Seq<int>,r:u64| #[trigger] crt_pair(t,i,s,w,x,y,z,r)
            ==> replay(d,x,y,z)==Some(w) && s==replay_table(d,w) && r==w[13].value,
{
    let d=choose |d:Seq<Definition>| #[trigger] fixed_library(t,d);
    let n=t.rows@.len() as usize;
    characterize(t,m,n,i,x,y,z);
    replay_matches(t,d,x,y,z);
    table_matches(t,d,build(x,y,z));
    assert(replay_bodies(t,d,i,x,y,z) <==> bodies(t,i,x,y,z));
    if bodies(t,i,x,y,z) {
        let w=build(x,y,z);
        from_crt(t.source.0@,m,n,t,i,construct::word_table(w),w,x,y,z,w[13].value);
    }
    assert forall |w:Seq<Word>,s:Seq<int>,r:u64| #[trigger] crt_pair(t,i,s,w,x,y,z,r)
        implies replay(d,x,y,z)==Some(w) && s==replay_table(d,w) && r==w[13].value by {
        from_crt(t.source.0@,m,n,t,i,s,w,x,y,z,r);
    }
    d
}
}
