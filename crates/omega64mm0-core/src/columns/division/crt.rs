//! Residues modulo 3, 4 and 5 reconstructed by a shared 64-column table.
use super::*;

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

pub proof fn construct_path(x:u64,y:u64,z:u64)
    requires x<3,y<4,z<5,
    ensures ({
        let w=build(x,y,z);
        &&& crt_wire(w,x,y,z,construct::word_table(w)) && shape(construct::word_table(w))
        &&& residues(w[13].value as int,x,y,z)
        &&& forall |i:int| 0<=i<14 ==> result(#[trigger] w[i])
    }),
{
    let w=build(x,y,z);
    prove_slots(w,x,y,z);
    crt_formula(x,y,z);
    let t=(40*x+45*y+36*z)%60;
    assert(t==3*(t/3)+x && t==4*(t/4)+y && t==5*(t/5)+z);
    assert(w[6].value==t && w[9].value==t && w[13].value==t);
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
        t==(40*x+45*y+36*z)%60,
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
}
