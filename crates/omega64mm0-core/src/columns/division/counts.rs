//! Low-to-high digit counts with the same 20 sound slots as division.
use super::*;

verus! {

pub struct Path {
    pub op:u64,
    pub x:u64,
    pub words:Seq<Word>,
}

pub open spec fn size(op:u64)->int {
    if op==4 {64int} else if op==6 {30int} else {3int}
}

pub open spec fn union_id(x:u64,k:int)->int {
    16+2*digit(x as int,2*k)+digit(x as int,2*k+1)
}

pub open spec fn wire(p:Path,s:Seq<int>,k:int)->bool {
    let w=p.words[k];
    &&& uses(w,s)
    &&& w.sub==(p.op==6)
    &&& w.left==if k>0 {p.words[k-1].value} else if p.op==6 {30u64} else {0u64}
    &&& w.right==if p.op==6 {s[union_id(p.x,k)]}
        else {digit(p.x as int,if p.op==4 {k} else {k+3})}
}

pub open spec fn wiring(p:Path,s:Seq<int>)->bool {
    &&& p.op==4 || p.op==6 || (p.op==17 && p.x<64)
    &&& p.words.len()==size(p.op)
    &&& forall |k:int| 0<=k<size(p.op) ==> #[trigger] wire(p,s,k)
    &&& forall |j:int| 0<=j<20 && #[trigger] s[j]>=0 ==>
        exists |k:int| 0<=k<size(p.op) && (visits(#[trigger] p.words[k],j)
            || (p.op==6 && union_id(p.x,k)==j))
}

pub open spec fn last(p:Path)->Request {
    let w=p.words[size(p.op)-1];
    Request{x:0,positive:false,quotient:false,gx:seq![],gy:seq![],
        before:w,after:w,work:Run{n:0,y:0,q:0,r:seq![],sub:seq![]}}
}

pub open spec fn pair(u:Expected,row:int,s:Seq<int>,p:Path,t:u64)->bool {
    &&& 0<=row && sound(u,2*row+1,s) && wiring(p,s)
    &&& u.rows@[2*row].0@==call_text(u,2,bits(u,last(p),t,0))
}

// Count set bits or zero base-four digits directly in the source.
// No reference to the path, table entries or intermediate words.
pub open spec fn tally(op:u64,x:u64,n:int)->int
    decreases n,
{
    if n<=0 {0int} else {
        tally(op,x,n-1) + if op==6 {
            if high(x as int,2*(n-1))%4==0 {1int} else {0int}
        } else {digit(x as int,if op==4 {n-1} else {n+2})}
    }
}

proof fn zero_pair(x:u64,k:int,s:Seq<int>)
    requires 0<=k<30,shape(s),s[union_id(x,k)]>=0,
        forall |j:int| 0<=j<20 ==> #[trigger] correct(s,j),
    ensures s[union_id(x,k)]==if high(x as int,2*k)%4==0 {0int} else {1int},
{
    let j=union_id(x,k);
    assert(16<=j<20);
    assert(correct(s,j));
    assert(high(x as int,2*k+1)==high(x as int,2*k)/2);
}

proof fn prefix(p:Path,s:Seq<int>,n:int)
    requires wiring(p,s),shape(s),0<=n<=size(p.op),
        forall |j:int| 0<=j<20 ==> #[trigger] correct(s,j),
        forall |k:int| 0<=k<size(p.op) ==> result(#[trigger] p.words[k]),
    ensures 0<=tally(p.op,p.x,n)<=n,
        n>0 ==> p.words[n-1].value==tally(p.op,p.x,n)+(if p.op==6 {30-n} else {0int}),
        n>0 ==> p.words[n-1].flags[64]==0,
    decreases n,
{
    if n>0 {
        let k=n-1;
        let w=p.words[k];
        prefix(p,s,k);
        assert(wire(p,s,k));
        assert(result(w));
        if p.op==6 {
            assert(s[union_id(p.x,k)]==w.right);
            zero_pair(p.x,k,s);
        }
        assert(0<=w.left+signed(w.sub,w.right as int)<=64);
        assert(w.flags[64]==0);
    }
}

pub proof fn from_pair(target:Seq<u8>,mmb:Seq<u8>,n:usize,u:Expected,row:int,s:Seq<int>,
    p:Path,t:u64)
    requires crate::checked(target,mmb,n),u.source.0@==target,
        crate::reference::established(crate::GENESIS@),
        crate::text::canonical_text(u),pair(u,row,s,p,t),
    ensures n==u.rows@.len(),t==tally(p.op,p.x,size(p.op)),t<=size(p.op),
        p.op==4 || p.op==6 || (p.op==17 && p.x<64),
        forall |k:int| 0<=k<size(p.op) ==> result(#[trigger] p.words[k])
            && p.words[k].flags[64]==0
            && p.words[k].value==tally(p.op,p.x,k+1)+(if p.op==6 {29-k} else {0int}),
{
    let (v,d)=open_sound(target,mmb,n,u,row,s);
    let m=size(p.op);
    assert forall |k:int| 0<=k<m implies
        result(#[trigger] p.words[k]) && valid_word(p.words[k]) by {
        assert(wire(p,s,k));
        checked_word(p.words[k],s);
        exact_word(p.words[k]);
    }
    assert forall |k:int| 0<=k<m implies result(#[trigger] p.words[k])
        && p.words[k].flags[64]==0
        && p.words[k].value==tally(p.op,p.x,k+1)+(if p.op==6 {29-k} else {0int}) by {
        prefix(p,s,k+1);
    }
    prefix(p,s,m);
    assert(wire(p,s,m-1));
    close_witness(v,d,u,2*row,last(p),t);
}
}
