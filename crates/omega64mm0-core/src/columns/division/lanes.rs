//! Six base-1024 lanes. The checked sound board supplies the arithmetic
//! entries and the running union of the six subtraction borrows.
use super::*;

verus! {

pub struct Path {
    pub x:u64,
    pub y:u64,
    pub z:u64,
    pub hit:bool,
    pub words:Seq<Word>,
    pub miss:Seq<int>,
}

pub open spec fn lane(x:u64,i:int)->int {
    high(x as int,10*i)%1024
}

pub open spec fn enough(p:Path,i:int)->bool {
    lane(p.x,i)>=lane(p.z,i)
}

pub open spec fn enabled(p:Path)->bool {
    forall |i:int| 0<=i<6 ==> #[trigger] enough(p,i)
}

pub open spec fn changed(p:Path,i:int)->int {
    lane(p.x,i)-lane(p.z,i)+lane(p.y,i)
}

pub open spec fn packed(p:Path,i:int)->int
    decreases 6-i,
{
    if i>=6 {0} else {changed(p,i)+1024*packed(p,i+1)}
}

pub open spec fn head_bits(x:u64)->int {
    (x as int)/1152921504606846976*1152921504606846976
}

pub open spec fn overflow_free(p:Path,i:int)->bool {
    0<=changed(p,i)<512
}

pub open spec fn format_ok(p:Path,i:int)->bool {
    lane(p.x,i)<512 && lane(p.y,i)<512 && lane(p.z,i)<512
}

pub open spec fn outcome(p:Path,t:u64)->bool {
    &&& p.y<1152921504606846976 && p.z<1152921504606846976
    &&& forall |i:int| 0<=i<6 ==> #[trigger] format_ok(p,i)
    &&& (p.miss[6]==0)==enabled(p)
    &&& !p.hit ==> head_bits(t)==head_bits(p.x)
    &&& !p.hit ==> forall |i:int| 0<=i<6 ==> #[trigger] lane(t,i)==
        (if enabled(p) {changed(p,i)} else {lane(p.x,i)})
    &&& if enabled(p) {
        &&& forall |i:int| 0<=i<6 ==> #[trigger] overflow_free(p,i)
        &&& t==if p.hit {1int} else {head_bits(p.x)+packed(p,0)}
    } else {
        &&& t==if p.hit {0u64} else {p.x}
    }
}

pub open spec fn size(p:Path)->int {
    if p.miss[6]==1 {27int} else {39int}
}

pub open spec fn strict(w:Word,x:int,y:int)->bool {
    w.sub && w.left==x && w.right==y && w.flags[64]==1
}

pub open spec fn flag_slot(p:Path,i:int)->int {
    16+2*p.miss[i]+p.words[5+4*i].flags[64]
}

pub open spec fn stage(p:Path,s:Seq<int>,i:int)->bool {
    let w=p.words;
    let k=2+4*i;
    let h=26+2*i;
    &&& strict(w[k],lane(p.x,i),512)
    &&& strict(w[k+1],lane(p.y,i),512)
    &&& strict(w[k+2],lane(p.z,i),512)
    &&& w[k+3].sub && w[k+3].left==w[k].left && w[k+3].right==w[k+2].left
    &&& s[flag_slot(p,i)]==p.miss[i+1]
    &&& p.miss[6]==0 ==> ({
        &&& !w[h].sub && w[h].left==w[k+3].value && w[h].right==w[k+1].left
        &&& w[h].flags[64]==0 && strict(w[h+1],w[h].value as int,512)
    })
}

// Pack only outputs from the checked additions. No result equation is
// supplied for the selected instruction.
pub open spec fn low(p:Path,i:int)->int
    decreases 6-i,
{
    if i>=6 {0} else {p.words[26+2*i].value+1024*low(p,i+1)}
}

pub open spec fn wiring(p:Path,s:Seq<int>)->bool {
    let w=p.words;
    let end=w[size(p)-1];
    &&& p.miss.len()==7 && p.miss[0]==0
    &&& forall |i:int| 0<=i<=6 ==> 0<= #[trigger] p.miss[i]<2
    &&& w.len()==size(p)
    &&& forall |i:int| 0<=i<w.len() ==> uses(#[trigger] w[i],s)
    &&& forall |j:int| 0<=j<20 && #[trigger] s[j]>=0 ==> (
        (exists |i:int| 0<=i<w.len() && visits(#[trigger] w[i],j))
        || (exists |i:int| 0<=i<6 && #[trigger] flag_slot(p,i)==j))
    &&& strict(w[0],p.y as int,1152921504606846976)
    &&& strict(w[1],p.z as int,1152921504606846976)
    &&& forall |i:int| 0<=i<6 ==> #[trigger] stage(p,s,i)
    &&& if p.hit {
        &&& end.sub && end.left==1 && end.right==p.miss[6]
    } else {
        &&& !end.sub && end.left==head_bits(p.x)
        &&& end.right==if p.miss[6]==1 {(p.x as int)%1152921504606846976} else {low(p,0)}
    }
}

pub open spec fn last(p:Path)->Request {
    let w=p.words[size(p)-1];
    Request{x:0,positive:false,quotient:false,gx:seq![],gy:seq![],
        before:w,after:w,work:Run{n:0,y:0,q:0,r:seq![],sub:seq![]}}
}

pub open spec fn pair(u:Expected,row:int,s:Seq<int>,p:Path,t:u64)->bool {
    &&& 0<=row && sound(u,2*row+1,s) && wiring(p,s)
    &&& u.rows@[2*row].0@==call_text(u,2,bits(u,last(p),t,0))
}

spec fn certified(p:Path)->bool {
    forall |i:int| 0<=i<p.words.len() ==> result(#[trigger] p.words[i])
}

proof fn guards(p:Path,s:Seq<int>,i:int)
    requires wiring(p,s),certified(p),0<=i<=6,
        forall |j:int| 0<=j<20 ==> #[trigger] correct(s,j),
    ensures (p.miss[i]==0)==(forall |k:int| 0<=k<i ==> #[trigger] enough(p,k)),
        forall |k:int| 0<=k<i ==> #[trigger] format_ok(p,k),
    decreases i,
{
    if i>0 {
        let k=i-1;
        guards(p,s,k);
        assert(stage(p,s,k));
        let h=2+4*k;
        let w=p.words;
        assert(result(w[h]) && result(w[h+1]) && result(w[h+2]));
        assert(format_ok(p,k));
        assert(result(w[h+3]));
        assert(uses(w[h+3],s));
        let j=flag_slot(p,k);
        assert(0<=w[h+3].flags[64]<2 && 0<=p.miss[k]<2);
        assert(16<=j<20 && correct(s,j));
        assert((p.miss[i]==0)==(p.miss[k]==0 && enough(p,k)));
        if p.miss[i]==0 {
            assert forall |a:int| 0<=a<i implies #[trigger] enough(p,a) by {
                if a<k {assert(enough(p,a));}
            }
        }
    }
}

proof fn increments(p:Path,s:Seq<int>,i:int)
    requires wiring(p,s),certified(p),enabled(p),p.miss[6]==0,0<=i<=6,
    ensures low(p,i)==packed(p,i),
        forall |k:int| i<=k<6 ==> #[trigger] overflow_free(p,k),
    decreases 6-i,
{
    if i<6 {
        increments(p,s,i+1);
        assert(stage(p,s,i) && enough(p,i));
        let h=26+2*i;
        let w=p.words;
        assert(result(w[5+4*i]));
        assert(w[5+4*i].flags[64]==0);
        assert(result(w[h]) && result(w[h+1]));
        assert(w[h].value==changed(p,i) && w[h].value<512);
        assert(overflow_free(p,i));
    }
}

proof fn packed_bound(p:Path,i:int)
    requires 0<=i<=6,forall |k:int| i<=k<6 ==> #[trigger] overflow_free(p,k),
    ensures 0<=packed(p,i)<radix(60-10*i),
    decreases 6-i,
{
    if i<6 {
        packed_bound(p,i+1);
        assert(overflow_free(p,i));
        reveal_with_fuel(radix,11);
        assert(radix(60-10*i)==1024*radix(60-10*(i+1)));
    }
}

// Recover a digit directly from the final word, including when x has
// a nonzero header. The shifted header stays above the remaining lanes.
proof fn recover_digit(p:Path,t:u64,i:int)
    requires 0<=i<6,t==head_bits(p.x)+packed(p,0),
        forall |k:int| 0<=k<6 ==> #[trigger] overflow_free(p,k),
    ensures lane(t,i)==changed(p,i),
        high(t as int,10*i)==((p.x as int)/1152921504606846976)*radix(60-10*i)+packed(p,i),
    decreases i,
{
    let h=(p.x as int)/1152921504606846976;
    let v=high(t as int,10*i);
    let r=radix(60-10*i);
    let next=radix(60-10*(i+1));
    if i==0 {
        assert(radix(60)==1152921504606846976int) by(compute_only);
    } else {
        recover_digit(p,t,i-1);
        let u=high(t as int,10*(i-1));
        let prev=radix(60-10*(i-1));
        reveal_with_fuel(radix,11);
        assert(prev==1024*r);
        assert(h*prev==1024*(h*r)) by(nonlinear_arith) requires prev==1024*r;
        assert(overflow_free(p,i-1));
        reveal_with_fuel(high,11);
        assert(v==u/1024);
        assert(u==1024*(h*r+packed(p,i))+changed(p,i-1));
        lemma_fundamental_div_mod_converse(u,1024,h*r+packed(p,i),changed(p,i-1));
    }
    assert(v==h*r+packed(p,i));
    reveal_with_fuel(radix,11);
    assert(r==1024*next);
    assert(h*r==1024*(h*next)) by(nonlinear_arith) requires r==1024*next;
    assert(overflow_free(p,i));
    assert(v==1024*(h*next+packed(p,i+1))+changed(p,i));
    lemma_fundamental_div_mod_converse(v,1024,h*next+packed(p,i+1),changed(p,i));
}

proof fn selection(p:Path,s:Seq<int>)
    requires wiring(p,s),certified(p),forall |j:int| 0<=j<20 ==> #[trigger] correct(s,j),
    ensures outcome(p,last(p).after.value),
{
    guards(p,s,6);
    let w=p.words;
    assert(result(w[0]) && result(w[1]));
    assert(enabled(p)==(p.miss[6]==0));
    if enabled(p) {
        increments(p,s,0);
        packed_bound(p,0);
        assert(radix(60)==1152921504606846976int) by(compute_only);
    }
    let end=last(p).after;
    assert(result(w[size(p)-1]));
    assert(0<=p.miss[6]<2);
    if !p.hit {
        let m=1152921504606846976int;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(p.x as int,m);
        assert(end.left<=15*m && end.right<m);
    }
    assert(end.flags[64]==0);
    if !p.hit {
        let m=1152921504606846976int;
        lemma_fundamental_div_mod_converse(end.value as int,m,(p.x as int)/m,end.right as int);
        if enabled(p) {
            assert forall |i:int| 0<=i<6 implies #[trigger] lane(end.value,i)==changed(p,i) by {
                recover_digit(p,end.value,i);
            }
        } else {
            assert(end.value==p.x);
        }
    }
}

pub proof fn from_pair(target:Seq<u8>,mmb:Seq<u8>,n:usize,u:Expected,row:int,s:Seq<int>,
    p:Path,t:u64)
    requires crate::checked(target,mmb,n),u.source.0@==target,
        crate::reference::established(crate::GENESIS@),
        crate::text::canonical_text(u),pair(u,row,s,p,t),
    ensures n==u.rows@.len(),outcome(p,t),t==last(p).after.value,
        forall |i:int| 0<=i<p.words.len() ==> result(#[trigger] p.words[i]),
{
    let (v,d)=open_sound(target,mmb,n,u,row,s);
    assert forall |i:int| 0<=i<p.words.len() implies
        result(#[trigger] p.words[i]) && valid_word(p.words[i]) by {
        assert(uses(p.words[i],s));
        checked_word(p.words[i],s);
        exact_word(p.words[i]);
    }
    selection(p,s);
    assert(uses(p.words[size(p)-1],s));
    close_witness(v,d,u,2*row,last(p),t);
}
}
