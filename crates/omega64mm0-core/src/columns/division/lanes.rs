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


// A prefix with no borrow. Format checks apply even on a miss, while
// the six increments are live only when the entire prefix succeeds.
pub open spec fn ready(x:u64,z:u64,n:int)->bool {
    forall |i:int| 0<=i<n ==> #[trigger] lane(x,i)>=lane(z,i)
}

pub open spec fn domain(x:u64,y:u64,z:u64)->bool {
    &&& y<1152921504606846976 && z<1152921504606846976
    &&& forall |i:int| 0<=i<6 ==> #[trigger] lane(x,i)<512 && lane(y,i)<512 && lane(z,i)<512
    &&& ready(x,z,6) ==> forall |i:int| 0<=i<6 ==>
        #[trigger] lane(x,i)-lane(z,i)+lane(y,i)<512
}

proof fn prefix(p:Path,n:int)
    requires 0<=n<=6,
    ensures ready(p.x,p.z,n)==(forall |i:int| 0<=i<n ==> #[trigger] enough(p,i)),
        n<6 ==> ready(p.x,p.z,n+1)==(ready(p.x,p.z,n) && enough(p,n)),
{
    if ready(p.x,p.z,n) {
        assert forall |i:int| 0<=i<n implies #[trigger] enough(p,i) by {
            assert(lane(p.x,i)>=lane(p.z,i));
        }
        if n<6 && enough(p,n) {
            assert forall |i:int| 0<=i<n+1 implies #[trigger] lane(p.x,i)>=lane(p.z,i) by {}
        }
    } else {
        let i=choose |i:int| 0<=i<n && #[trigger] lane(p.x,i)<lane(p.z,i);
        assert(!enough(p,i));
    }
}

pub open spec fn instruction(x:u64,y:u64,z:u64,hit:bool,j:int)->Word {
    let limit=1152921504606846976u64;
    if j<2 {canonical(if j==0 {y} else {z},limit,true)}
    else if j<26 {
        let i=(j-2)/4;
        let t=(j-2)%4;
        let a=if t==1 {y} else if t==2 {z} else {x};
        canonical(lane(a,i) as u64,if t==3 {lane(z,i) as u64} else {512},true)
    } else if ready(x,z,6) && j<38 {
        let i=(j-26)/2;
        let diff=lane(x,i)-lane(z,i);
        if j%2==0 {canonical(diff as u64,lane(y,i) as u64,false)}
        else {canonical((diff+lane(y,i)) as u64,512,true)}
    } else if hit {
        canonical(1,if ready(x,z,6) {0} else {1},true)
    } else {
        let inputs=Path{x,y,z,hit,words:seq![],miss:seq![]};
        let data=if ready(x,z,6) {packed(inputs,0)} else {(x as int)%(limit as int)};
        canonical(head_bits(x) as u64,data as u64,false)
    }
}

pub open spec fn build(x:u64,y:u64,z:u64,hit:bool)->Path {
    Path{x,y,z,hit,
        miss:Seq::new(7,|i:int|if ready(x,z,i) {0int} else {1int}),
        words:Seq::new(if ready(x,z,6) {39nat} else {27nat},
            |j:int|instruction(x,y,z,hit,j))}
}

pub open spec fn touched(p:Path,j:int)->bool {
    ||| exists |i:int| 0<=i<p.words.len() && visits(#[trigger] p.words[i],j)
    ||| exists |i:int| 0<=i<6 && #[trigger] flag_slot(p,i)==j
}

pub open spec fn table(p:Path)->Seq<int> {
    Seq::new(20,|id:int|if touched(p,id) {construct::entry(id)} else {-1int})
}

proof fn fill_slots(p:Path,k:int)
    requires 0<=k<p.words.len(),p.words[k]==canonical(
        p.words[k].left,p.words[k].right,p.words[k].sub),
    ensures result(p.words[k]),uses(p.words[k],table(p)),
{
    let w=p.words[k];
    all_inputs(w.left,w.right,w.sub);
    assert forall |j:int| 0<=j<64 implies table(p)[#[trigger] index(w,j)]==outputs(w,j) by {
        assert(encoded(w,j));
        assert(visits(w,index(w,j)));
        assert(touched(p,index(w,j)));
    }
}

proof fn make_word(p:Path,k:int)
    requires p==build(p.x,p.y,p.z,p.hit),0<=k<p.words.len(),
    ensures result(p.words[k]),uses(p.words[k],table(p)),
{
    let w=p.words[k];
    assert(w==instruction(p.x,p.y,p.z,p.hit,k));
    assert(w==canonical(w.left,w.right,w.sub));
    fill_slots(p,k);
}

proof fn make_stage(p:Path,i:int)
    requires p==build(p.x,p.y,p.z,p.hit),domain(p.x,p.y,p.z),certified(p),0<=i<6,
    ensures stage(p,table(p),i),
        p.miss[6]==0 ==> p.words[26+2*i].value==changed(p,i) && overflow_free(p,i),
{
    let w=p.words;
    let k=2+4*i;
    let h=26+2*i;
    prefix(p,i);
    assert(format_ok(p,i));
    assert(result(w[k]) && result(w[k+1]) && result(w[k+2]) && result(w[k+3]));
    assert(strict(w[k],lane(p.x,i),512));
    assert(strict(w[k+1],lane(p.y,i),512));
    assert(strict(w[k+2],lane(p.z,i),512));
    assert(w[k+3].left==lane(p.x,i) && w[k+3].right==lane(p.z,i));
    assert((w[k+3].flags[64]==1)==!enough(p,i));
    make_word(p,k+3);
    assert(0<=w[k+3].flags[64]<2);
    let id=flag_slot(p,i);
    assert(16<=id<20 && touched(p,id));
    assert(table(p)[id]==p.miss[i+1]);
    if p.miss[6]==0 {
        assert(ready(p.x,p.z,6));
        assert(enough(p,i) && overflow_free(p,i));
        assert(result(w[h]) && result(w[h+1]));
        assert(w[h].left==lane(p.x,i)-lane(p.z,i));
        assert(w[h].value==changed(p,i));
        assert(strict(w[h+1],w[h].value as int,512));
    }
}

proof fn join_low(p:Path,i:int)
    requires 0<=i<=6,p.words.len()==39,
        forall |j:int| 0<=j<6 ==> #[trigger] p.words[26+2*j].value==changed(p,j),
    ensures low(p,i)==packed(p,i),
        low(p,i)==packed(Path{x:p.x,y:p.y,z:p.z,hit:p.hit,words:seq![],miss:seq![]},i),
    decreases 6-i,
{
    if i<6 {
        join_low(p,i+1);
        assert(p.words[26+2*i].value==changed(p,i));
    }
}

proof fn make_end(p:Path)
    requires p==build(p.x,p.y,p.z,p.hit),
        forall |i:int| 0<=i<6 && p.miss[6]==0 ==>
            #[trigger] p.words[26+2*i].value==changed(p,i) && overflow_free(p,i),
    ensures ({
        let end=p.words[size(p)-1];
        if p.hit {end.sub && end.left==1 && end.right==p.miss[6]}
        else {!end.sub && end.left==head_bits(p.x)
            && end.right==if p.miss[6]==1 {(p.x as int)%1152921504606846976} else {low(p,0)}}
    }),
{
    if p.miss[6]==0 {
        assert forall |i:int| 0<=i<6 implies #[trigger] overflow_free(p,i) by {
            assert(p.words[26+2*i].value==changed(p,i));
        }
        packed_bound(p,0);
        assert(radix(60)==1152921504606846976int) by(compute_only);
        join_low(p,0);
    }
    assert(p.words[size(p)-1]==instruction(p.x,p.y,p.z,p.hit,size(p)-1));
}

pub proof fn construct_path(x:u64,y:u64,z:u64,hit:bool)
    requires domain(x,y,z),
    ensures ({
        let p=build(x,y,z,hit);
        &&& shape(table(p)) && wiring(p,table(p))
        &&& outcome(p,last(p).after.value)
        &&& forall |j:int| 0<=j<p.words.len() ==> result(#[trigger] p.words[j])
    }),
{
    let p=build(x,y,z,hit);
    let s=table(p);
    assert forall |j:int| 0<=j<20 implies #[trigger] correct(s,j) by {
        if j<16 {construct::entry_correct(j);}
    }
    assert forall |j:int| 0<=j<20 && #[trigger] s[j]>=0 implies touched(p,j) by {}
    assert forall |j:int| 0<=j<p.words.len() implies
        result(#[trigger] p.words[j]) && uses(p.words[j],s) by {
        make_word(p,j);
    }
    assert forall |i:int| 0<=i<6 implies #[trigger] stage(p,s,i) by {make_stage(p,i);}
    assert forall |i:int| 0<=i<6 && p.miss[6]==0 implies
        #[trigger] p.words[26+2*i].value==changed(p,i) && overflow_free(p,i) by {
        make_stage(p,i);
    }
    make_end(p);
    assert(result(p.words[0]) && result(p.words[1]));
    assert(strict(p.words[0],y as int,1152921504606846976));
    assert(strict(p.words[1],z as int,1152921504606846976));
    assert(wiring(p,s));
    selection(p,s);
}


proof fn unique_word(a:Word,b:Word,s:Seq<int>,t:Seq<int>)
    requires shape(s),shape(t),uses(a,s),uses(b,t),result(a),result(b),
        forall |id:int| 0<=id<20 ==> #[trigger] correct(s,id),
        forall |id:int| 0<=id<20 ==> #[trigger] correct(t,id),
        a.sub==b.sub,a.left==b.left,a.right==b.right,
    ensures a==b,
{
    checked_word(a,s);
    checked_word(b,t);
    construct::same_word(a,b);
}

proof fn recover_word(p:Path,s:Seq<int>,b:Path,t:Seq<int>,k:int)
    requires shape(s),shape(t),wiring(p,s),wiring(b,t),certified(p),certified(b),
        forall |id:int| 0<=id<20 ==> #[trigger] correct(s,id),
        forall |id:int| 0<=id<20 ==> #[trigger] correct(t,id),
        p.x==b.x,p.y==b.y,p.z==b.z,p.hit==b.hit,p.miss==b.miss,
        p.miss[6]==0 ==> low(p,0)==low(b,0),0<=k<size(p),
    ensures p.words[k]==b.words[k],
{
    let w=p.words;
    let v=b.words;
    if 2<=k<26 {
        let i=(k-2)/4;
        assert(stage(p,s,i) && stage(b,t,i));
        assert(2+4*i<=k<=5+4*i);
    } else if 26<=k<size(p)-1 {
        let i=(k-26)/2;
        let j=5+4*i;
        let h=26+2*i;
        assert(stage(p,s,i) && stage(b,t,i));
        assert(result(w[j]) && result(v[j]));
        assert(w[j].value==v[j].value);
        assert(result(w[h]) && result(v[h]));
        assert(w[h].value==v[h].value);
    }
    assert(w[k].left==v[k].left && w[k].right==v[k].right && w[k].sub==v[k].sub);
    unique_word(w[k],v[k],s,t);
}

proof fn precise(p:Path,s:Seq<int>,id:int)
    requires wiring(p,s),shape(s),0<=id<20,correct(s,id),
    ensures s[id]==table(p)[id],
{
    if touched(p,id) {
        if exists |k:int| 0<=k<p.words.len() && visits(#[trigger] p.words[k],id) {
            let k=choose |k:int| 0<=k<p.words.len() && visits(#[trigger] p.words[k],id);
            let w=p.words[k];
            assert(uses(w,s));
            let j=choose |j:int| 0<=j<64 && #[trigger] index(w,j)==id;
            assert(s[index(w,j)]==outputs(w,j));
            assert(w.flags[j+1]>=0);
        } else {
            let i=choose |i:int| 0<=i<6 && #[trigger] flag_slot(p,i)==id;
            assert(stage(p,s,i));
            assert(0<=p.miss[i+1]<2);
        }
        assert(s[id]>=0);
        if id<16 {construct::entry_correct(id);}
    }
}

proof fn recover(p:Path,s:Seq<int>,r:u64)
    requires shape(s),wiring(p,s),certified(p),outcome(p,r),
        forall |id:int| 0<=id<20 ==> #[trigger] correct(s,id),
    ensures domain(p.x,p.y,p.z),p==build(p.x,p.y,p.z,p.hit),s==table(p),
{
    prefix(p,6);
    assert forall |i:int| 0<=i<6 implies #[trigger] lane(p.x,i)<512
        && lane(p.y,i)<512 && lane(p.z,i)<512 by {assert(format_ok(p,i));}
    if ready(p.x,p.z,6) {
        assert forall |i:int| 0<=i<6 implies
            #[trigger] lane(p.x,i)-lane(p.z,i)+lane(p.y,i)<512 by {
            assert(overflow_free(p,i));
        }
    }
    construct_path(p.x,p.y,p.z,p.hit);
    let b=build(p.x,p.y,p.z,p.hit);
    let t=table(b);
    assert forall |id:int| 0<=id<20 implies #[trigger] correct(t,id) by {
        if id<16 {construct::entry_correct(id);}
    }
    assert forall |i:int| 0<=i<=6 implies #[trigger] p.miss[i]==b.miss[i] by {
        guards(p,s,i);
        prefix(p,i);
        assert(0<=p.miss[i]<2);
    }
    assert(ext_equal(p.miss,b.miss));
    if p.miss[6]==0 {
        increments(p,s,0);
        increments(b,t,0);
        same_data(p,b,0);
    }
    assert forall |k:int| 0<=k<size(p) implies #[trigger] p.words[k]==b.words[k] by {
        recover_word(p,s,b,t,k);
    }
    assert(ext_equal(p.words,b.words));
    assert forall |id:int| 0<=id<20 implies #[trigger] s[id]==table(p)[id] by {
        precise(p,s,id);
    }
    assert(ext_equal(s,table(p)));
}

proof fn same_data(p:Path,b:Path,i:int)
    requires p.x==b.x,p.y==b.y,p.z==b.z,0<=i<=6,
    ensures packed(p,i)==packed(b,i),
    decreases 6-i,
{
    if i<6 {same_data(p,b,i+1);}
}

pub open spec fn bodies(t:Expected,i:int,x:u64,y:u64,z:u64,hit:bool)->bool {
    let p=build(x,y,z,hit);
    &&& domain(x,y,z) && 0<=i && 2*i+1<t.rows@.len()
    &&& t.rows@[2*i].0@==call_text(t,2,bits(t,last(p),last(p).after.value,0))
    &&& t.rows@[2*i+1].0@==call_text(t,2,entries(t,table(p),0))
}

pub proof fn characterize(t:Expected,m:Seq<u8>,n:usize,i:int,x:u64,y:u64,z:u64,hit:bool)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,n),crate::text::canonical_text(t),
    ensures bodies(t,i,x,y,z,hit) <==> (exists |p:Path,s:Seq<int>,r:u64|
        p.x==x && p.y==y && p.z==z && p.hit==hit && #[trigger] pair(t,i,s,p,r)),
        bodies(t,i,x,y,z,hit) ==> ({
            let b=build(x,y,z,hit);
            pair(t,i,table(b),b,last(b).after.value)
        }),
{
    if bodies(t,i,x,y,z,hit) {
        construct_path(x,y,z,hit);
        let b=build(x,y,z,hit);
        assert(pair(t,i,table(b),b,last(b).after.value));
    }
    if exists |p:Path,s:Seq<int>,r:u64|
        p.x==x && p.y==y && p.z==z && p.hit==hit && #[trigger] pair(t,i,s,p,r) {
        let (p,s,r)=choose |p:Path,s:Seq<int>,r:u64|
            p.x==x && p.y==y && p.z==z && p.hit==hit && #[trigger] pair(t,i,s,p,r);
        from_pair(t.source.0@,m,n,t,i,s,p,r);
    }
}

pub proof fn from_pair(target:Seq<u8>,mmb:Seq<u8>,n:usize,u:Expected,row:int,s:Seq<int>,
    p:Path,t:u64)
    requires crate::checked(target,mmb,n),u.source.0@==target,
        crate::reference::established(crate::GENESIS@),
        crate::text::canonical_text(u),pair(u,row,s,p,t),
    ensures n==u.rows@.len(),outcome(p,t),t==last(p).after.value,
        domain(p.x,p.y,p.z),p==build(p.x,p.y,p.z,p.hit),s==table(p),
        bodies(u,row,p.x,p.y,p.z,p.hit),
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
    recover(p,s,t);
}
}
