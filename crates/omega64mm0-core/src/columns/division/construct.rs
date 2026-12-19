//! Construct the MM0 table wiring from the operands of a division.
use super::*;
use vstd::arithmetic::div_mod::{lemma_div_denominator,lemma_fundamental_div_mod};

verus! {
proof fn same_flags(a:Word,b:Word,j:int)
    requires links(a),links(b),valid_word(a),valid_word(b),0<=j<=64,
        a.sub==b.sub,a.left==b.left,a.right==b.right,
    ensures a.flags[j]==b.flags[j],
    decreases j,
{
    if j>0 {
        same_flags(a,b,j-1);
        assert(equation(a,j-1));
        assert(equation(b,j-1));
    }
}

pub(super) proof fn same_word(a:Word,b:Word)
    requires links(a),links(b),valid_word(a),valid_word(b),
        a.sub==b.sub,a.left==b.left,a.right==b.right,a.value==b.value,
    ensures a==b,
{
    assert forall |j:int| 0<=j<=64 implies #[trigger] a.flags[j]==b.flags[j] by {
        same_flags(a,b,j);
    }
    assert(ext_equal(a.flags,b.flags));
}

pub(super) proof fn same_run(a:Run,b:Run)
    requires trials(a),trials(b),a.n==b.n,a.y==b.y,
        a.r[64]==0,b.r[64]==0,
        a.n==(a.q as int)*(a.y as int)+a.r[0],b.n==(b.q as int)*(b.y as int)+b.r[0],
        a.r[0]<a.y,b.r[0]<b.y,
    ensures a==b,
{
    lemma_fundamental_div_mod_converse(a.n as int,a.y as int,a.q as int,a.r[0] as int);
    lemma_fundamental_div_mod_converse(b.n as int,b.y as int,b.q as int,b.r[0] as int);
    assert forall |i:int| 0<=i<64 implies #[trigger] a.sub[i]==b.sub[i] by {
        assert(trial(a,i));
        assert(trial(b,i));
        same_word(a.sub[i],b.sub[i]);
    }
    assert forall |i:int| 0<=i<=64 implies #[trigger] a.r[i]==b.r[i] by {
        if i<64 {assert(trial(a,i));assert(trial(b,i));}
    }
    assert(ext_equal(a.sub,b.sub));
    assert(ext_equal(a.r,b.r));
}

proof fn div_high(x:u64,y:u64,i:int)
    requires y>0,0<=i<=64,
    ensures high((x/y) as int,i)==high(x as int,i)/(y as int),
    decreases i,
{
    if i>0 {
        div_high(x,y,i-1);
        bounded_prefix(x,i-1);
        let p=high(x as int,i-1);
        lemma_div_denominator(p,y as int,2);
        lemma_div_denominator(p,2,y as int);
    }
}

// Bring down one bit. The trial word is bounded by the input prefix
// even when twice the divisor needs 65 bits.
proof fn trial_bit(p:int,d:int)
    requires 0<=p,d>0,
    ensures ({
        let a=p%(2*d);
        &&& 0<=a<=p
        &&& a==2*((p/2)%d)+p%2
        &&& (p/d)%2==if a<d {0int} else {1int}
        &&& p%d==if a<d {a} else {a-d}
    }),
{
    let q=p/(2*d);
    let a=p%(2*d);
    lemma_div_denominator(p,2,d);
    lemma_fundamental_div_mod(p,2*d);
    lemma_fundamental_div_mod(p/2,d);
    assert(0<=q);
    assert(0<=(2*d)*q && (2*d)*q==2*(d*q)) by(nonlinear_arith)
        requires d>0,q>=0;
    if a<d {
        assert(p==d*(2*q)+a) by(nonlinear_arith) requires p==(2*d)*q+a;
        lemma_fundamental_div_mod_converse(p,d,2*q,a);
    } else {
        assert(p==d*(2*q+1)+(a-d)) by(nonlinear_arith) requires p==(2*d)*q+a;
        lemma_fundamental_div_mod_converse(p,d,2*q+1,a-d);
    }
}

pub open spec fn restore_input(x:u64,y:u64)->Run {
    let d=y as int;
    Run{n:x,y,q:if y==0 {0u64} else {(x/y) as u64},
        r:Seq::new(65,|i:int| if y==0 {0u64} else {(high(x as int,i)%d) as u64}),
        sub:Seq::new(64,|i:int|canonical(
            if y==0 {0u64} else {(high(x as int,i)%(2*d)) as u64},y,true))}
}

pub(super) proof fn restore_steps(x:u64,y:u64)
    requires y>0,
    ensures run(restore_input(x,y)),restore_input(x,y).r[0]==x%y,
{
    let w=restore_input(x,y);
    bound(x,64);
    lemma_fundamental_div_mod_converse(0,y as int,0,0);
    assert(w.r[64]==0);
    assert forall |i:int| 0<=i<64 implies #[trigger] step(w,i) by {
        let p=high(x as int,i);
        let a=p%(2*(y as int));
        bounded_prefix(x,i);
        div_high(x,y,i);
        trial_bit(p,y as int);
        assert(w.r[i+1]==(p/2)%(y as int));
        assert(w.sub[i]==canonical(a as u64,y,true));
        all_inputs(a as u64,y,true);
        assert(w.sub[i].flags[64]==0 || w.sub[i].flags[64]==1);
    }
}

pub open spec fn seen(y:u64,j:int)->bool
    decreases j,
{
    j>0 && (seen(y,j-1) || digit(y as int,j-1)==1)
}

pub(super) proof fn unseen(y:u64,j:int)
    requires 0<=j<=64,!seen(y,j),
    ensures (high(y as int,j)==0)==(y==0),
    decreases j,
{
    if j>0 {
        unseen(y,j-1);
        assert(digit(y as int,j-1)==0);
    }
}

pub open spec fn entry(id:int)->int {
    if id<16 {2*sum_wire(id%8)+flag_wire(id%8,id>=8)}
    else if id==16 {0} else {1}
}

pub(super) proof fn entry_correct(id:int)
    requires 0<=id<16,
    ensures id/4%2+signed(id>=8,id/2%2+id%2)
        ==entry(id)/2+signed(id>=8,2*(entry(id)%2)),
{
    column_identity(id/4%2,id/2%2,id%2,id>=8);
    assert(4*(id/4%2)+2*(id/2%2)+id%2==id%8);
}


pub open spec fn scan(x:u64)->Seq<int> {
    Seq::new(65,|j:int| if seen(x,j) {1int} else {0int})
}

pub open spec fn build(x:u64,y:u64,p:bool,q:bool)->Request {
    let before=canonical(x,1,true);
    let w=restore_input(if p {before.value} else {x},y);
    let t=w.sub[0];
    let after=if p {canonical(w.r[0],1,false)}
        else {canonical(t.left,if t.flags[64]==1 {0u64} else {y},true)};
    Request{x,positive:p,quotient:q,gx:scan(x),gy:scan(y),before,after,work:w}
}

pub open spec fn table(v:Request)->Seq<int> {
    Seq::new(20,|id:int| if visited(v,id) {entry(id)} else {-1int})
}

proof fn word_used(v:Request,w:Word)
    requires w==canonical(w.left,w.right,w.sub),
        (v.positive && w==v.before) || (!v.quotient && w==v.after)
        || (exists |i:int| 0<=i<64 && #[trigger] v.work.sub[i]==w),
    ensures uses(w,table(v)),result(w),
{
    all_inputs(w.left,w.right,w.sub);
    assert forall |j:int| 0<=j<64 implies table(v)[#[trigger] index(w,j)]==outputs(w,j) by {
        let id=index(w,j);
        assert(encoded(w,j));
        assert(visits(w,id));
        if !(v.positive && w==v.before) && !(!v.quotient && w==v.after) {
            let i=choose |i:int|0<=i<64 && #[trigger] v.work.sub[i]==w;
            assert(visits(v.work.sub[i],id));
        }
        assert(visited(v,id));
    }
}

proof fn guarded(v:Request,y:u64)
    requires y>0,(v.positive && v.x==y && v.gx==scan(y)) || (v.work.y==y && v.gy==scan(y)),
    ensures guard(y,scan(y),table(v)),
{
    let g=scan(y);
    if !seen(y,64) {
        unseen(y,64);
        bound(y,64);
    }
    assert forall |j:int| 0<=j<64 implies table(v)[#[trigger] guard_id(y,g,j)]==g[j+1] by {
        let id=guard_id(y,g,j);
        assert(visits_guard(y,g,id));
        assert(visited(v,id));
        assert(seen(y,j+1)==(seen(y,j) || digit(y as int,j)==1));
    }
}

proof fn wire(x:u64,y:u64,p:bool,q:bool)
    requires y>0,p ==> x>0,
    ensures connected(build(x,y,p,q),table(build(x,y,p,q))),
{
    let v=build(x,y,p,q);
    let w=v.work;
    guarded(v,y);
    if p {
        guarded(v,x);
        word_used(v,v.before);
    }
    restore_steps(w.n,y);
    assert forall |i:int| 0<=i<64 implies #[trigger] step(w,i) && uses(w.sub[i],table(v)) by {
        word_used(v,w.sub[i]);
    }
    if !q {word_used(v,v.after);}
}

proof fn checked_entries(v:Request)
    ensures shape(table(v)),forall |id:int| 0<=id<20 ==> #[trigger] correct(table(v),id),
{
    let s=table(v);
    assert forall |id:int| 0<=id<20 implies #[trigger] correct(s,id) by {
        if s[id]>=0 && id<16 {entry_correct(id);}
    }
}

pub proof fn construct(x:u64,y:u64,p:bool,q:bool)
    requires y>0,p ==> x>0,
    ensures ({
        let v=build(x,y,p,q);
        &&& connected(v,table(v)) && shape(table(v)) && outcome(v)
        &&& answer(v) as int==if q {(v.work.n as int)/(y as int)} else {(v.work.n as int)%(y as int)+(if p {1int} else {0int})}
    }),
{
    wire(x,y,p,q);
    let v=build(x,y,p,q);
    let s=table(v);
    checked_entries(v);
    division(v,s);
}

proof fn guard_exact(x:u64,g:Seq<int>,s:Seq<int>,i:int)
    requires guard(x,g,s),0<=i<=64,forall |j:int| 0<=j<20 ==> #[trigger] correct(s,j),
    ensures g[i]==scan(x)[i],
    decreases i,
{
    if i>0 {
        guard_exact(x,g,s,i-1);
        let id=guard_id(x,g,i-1);
        assert(0<=g[i-1]<2 && 0<=g[i]<2);
        assert(s[id]==g[i] && correct(s,id));
    }
}

proof fn full_guard(x:u64,g:Seq<int>,s:Seq<int>)
    requires guard(x,g,s),forall |j:int| 0<=j<20 ==> #[trigger] correct(s,j),
    ensures g==scan(x),
{
    assert forall |i:int| 0<=i<=64 implies #[trigger] g[i]==scan(x)[i] by {
        guard_exact(x,g,s,i);
    }
    assert(ext_equal(g,scan(x)));
}

// Ordinary division ignores the pre-decrement and dividend guard.
// Quotients ignore the last restoration or increment word.
pub open spec fn active(v:Request,b:Request)->bool {
    &&& v.x==b.x && v.positive==b.positive && v.quotient==b.quotient
    &&& v.work==b.work && v.gy==b.gy
    &&& v.positive ==> v.gx==b.gx && v.before==b.before
    &&& !v.quotient ==> v.after==b.after
}

proof fn active_unique(v:Request,s:Seq<int>)
    requires connected(v,s),shape(s),forall |j:int| 0<=j<20 ==> #[trigger] correct(s,j),
    ensures active(v,build(v.x,v.work.y,v.positive,v.quotient)),
        outcome(v),derived(v),v.work.y>0,v.positive ==> v.x>0,
{
    let x=v.x;
    let y=v.work.y;
    let p=v.positive;
    let q=v.quotient;
    let b=build(x,y,p,q);
    division(v,s);
    construct(x,y,p,q);
    let r=table(b);
    checked_entries(b);
    division(b,r);
    same_run(v.work,b.work);
    full_guard(y,v.gy,s);
    if p {
        full_guard(x,v.gx,s);
        checked_word(v.before,s);
        checked_word(b.before,r);
        same_word(v.before,b.before);
    }
    if !q {same_word(v.after,b.after);}
}

proof fn used_slot(v:Request,s:Seq<int>,j:int)
    requires connected(v,s),shape(s),0<=j<20,visited(v,j),
    ensures s[j]>=0,
{
    let w=v.work;
    if visits_guard(w.y,v.gy,j) {
        let i=choose |i:int| 0<=i<64 && #[trigger] guard_id(w.y,v.gy,i)==j;
        assert(s[guard_id(w.y,v.gy,i)]==v.gy[i+1]);
    } else if v.positive && visits_guard(v.x,v.gx,j) {
        let i=choose |i:int| 0<=i<64 && #[trigger] guard_id(v.x,v.gx,i)==j;
        assert(s[guard_id(v.x,v.gx,i)]==v.gx[i+1]);
    } else {
        let t=if v.positive && visits(v.before,j) {v.before}
            else if !v.quotient && visits(v.after,j) {v.after}
            else {
                assert(exists |k:int| 0<=k<64 && visits(#[trigger] w.sub[k],j));
                let k=choose |k:int| 0<=k<64 && visits(#[trigger] w.sub[k],j);
                assert(0<=k<64);
                assert(step(w,k));
                assert(uses(w.sub[k],s));
                w.sub[k]
            };
        assert(uses(t,s) && visits(t,j));
        let i=choose |i:int| 0<=i<64 && #[trigger] index(t,i)==j;
        assert(s[index(t,i)]==outputs(t,i) && t.flags[i+1]>=0);
    }
}

proof fn slot_value(s:Seq<int>,j:int)
    requires 0<=j<20,shape(s),s[j]>=0,correct(s,j),
    ensures s[j]==entry(j),
{
    if j<16 {entry_correct(j);}
}


// CRT and Hamilton boards contain only arithmetic slots. A slot belongs
// to the board precisely when a column of some intermediate word uses it.
pub open spec fn word_table(w:Seq<Word>)->Seq<int> {
    Seq::new(20,|j:int|if exists |i:int| 0<=i<w.len() && visits(#[trigger] w[i],j)
        {entry(j)} else {-1int})
}

pub(super) proof fn fill(w:Seq<Word>)
    requires forall |i:int| 0<=i<w.len() ==> #[trigger] w[i]==
        canonical(w[i].left,w[i].right,w[i].sub),
    ensures ({
        let s=word_table(w);
        &&& shape(s)
        &&& forall |id:int| 0<=id<20 ==> #[trigger] correct(s,id)
        &&& forall |id:int| 0<=id<20 && #[trigger] s[id]>=0 ==>
            exists |i:int| 0<=i<w.len() && visits(#[trigger] w[i],id)
        &&& forall |i:int| 0<=i<w.len() ==> uses(#[trigger] w[i],s) && result(w[i])
    }),
{
    let s=word_table(w);
    assert forall |id:int| 0<=id<20 implies #[trigger] correct(s,id) by {
        if id<16 {entry_correct(id);}
    }
    assert forall |i:int| 0<=i<w.len() implies uses(#[trigger] w[i],s) && result(w[i]) by {
        let a=w[i];
        assert(a==canonical(a.left,a.right,a.sub));
        all_inputs(a.left,a.right,a.sub);
        assert forall |k:int| 0<=k<64 implies s[#[trigger] index(a,k)]==outputs(a,k) by {
            assert(encoded(a,k));
            assert(visits(a,index(a,k)));
            assert(exists |h:int| 0<=h<w.len() && visits(#[trigger] w[h],index(a,k)));
        }
    }
}

pub(super) proof fn recover_words(w:Seq<Word>,s:Seq<int>)
    requires shape(s),
        forall |id:int| 0<=id<20 ==> #[trigger] correct(s,id),
        forall |id:int| 0<=id<20 && #[trigger] s[id]>=0 ==>
            exists |i:int| 0<=i<w.len() && visits(#[trigger] w[i],id),
        forall |i:int| 0<=i<w.len() ==> uses(#[trigger] w[i],s) && result(w[i]),
    ensures s==word_table(w),
        forall |i:int| 0<=i<w.len() ==> #[trigger] w[i]==canonical(w[i].left,w[i].right,w[i].sub),
{
    assert forall |i:int| 0<=i<w.len() implies #[trigger] w[i]==
        canonical(w[i].left,w[i].right,w[i].sub) by {
        let a=w[i];
        let b=canonical(a.left,a.right,a.sub);
        checked_word(a,s);
        all_inputs(a.left,a.right,a.sub);
        assert forall |j:int| 0<=j<64 implies #[trigger] equation(b,j) by {
            assert(encoded(b,j));
            column_identity(digit(b.left as int,j),digit(b.right as int,j),b.flags[j],b.sub);
        }
        same_word(a,b);
    }
    assert forall |id:int| 0<=id<20 implies #[trigger] s[id]==word_table(w)[id] by {
        if exists |i:int| 0<=i<w.len() && visits(#[trigger] w[i],id) {
            let i=choose |i:int| 0<=i<w.len() && visits(#[trigger] w[i],id);
            let a=w[i];
            assert(uses(a,s));
            let j=choose |j:int| 0<=j<64 && #[trigger] index(a,j)==id;
            assert(s[index(a,j)]==outputs(a,j) && a.flags[j+1]>=0);
            slot_value(s,id);
        }
    }
    assert(ext_equal(s,word_table(w)));
}

proof fn exact_table(v:Request,s:Seq<int>,b:Request)
    requires active(v,b),connected(v,s),shape(s),
        forall |j:int| 0<=j<20 ==> #[trigger] correct(s,j),
    ensures s==table(b),
{
    assert forall |j:int| 0<=j<20 implies #[trigger] s[j]==table(b)[j] by {
        assert(visited(v,j)==visited(b,j));
        if visited(v,j) {
            used_slot(v,s,j);
            slot_value(s,j);
        }
    }
    assert(ext_equal(s,table(b)));
}

proof fn active_bits(t:Expected,v:Request,b:Request,z:u64,k:int)
    requires active(v,b),0<=k<=64,
    ensures bits(t,v,z,k)==bits(t,b,z,k),
    decreases 64-k,
{
    if k<64 {active_bits(t,v,b,z,k+1);}
}

pub open spec fn bodies(t:Expected,i:int,x:u64,y:u64,p:bool,q:bool)->bool {
    let v=build(x,y,p,q);
    &&& y>0 && (p ==> x>0) && 0<=i && 2*i+1<t.rows@.len()
    &&& t.rows@[2*i].0@==call_text(t,2,bits(t,v,answer(v),0))
    &&& t.rows@[2*i+1].0@==call_text(t,2,entries(t,table(v),0))
}

// Only compare fields read by this operation. In particular a quotient
// never needs a fabricated final addition.
pub proof fn recover(t:Expected,m:Seq<u8>,n:usize,i:int,v:Request,s:Seq<int>,z:u64)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,n),crate::text::canonical_text(t),pair(t,i,s,v,z),
    ensures ({
        let b=build(v.x,v.work.y,v.positive,v.quotient);
        &&& n==t.rows@.len() && outcome(v) && z==answer(v) && z==answer(b)
        &&& active(v,b) && s==table(b)
        &&& bodies(t,i,v.x,v.work.y,v.positive,v.quotient)
    }),
{
    let (u,d)=open_sound(t.source.0@,m,n,t,i,s);
    active_unique(v,s);
    let b=build(v.x,v.work.y,v.positive,v.quotient);
    exact_table(v,s,b);
    active_bits(t,v,b,z,0);
    close_witness(u,d,t,2*i,v,z);
}

pub proof fn characterize(t:Expected,m:Seq<u8>,n:usize,i:int,x:u64,y:u64,p:bool,q:bool)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,n),crate::text::canonical_text(t),
    ensures bodies(t,i,x,y,p,q) <==> (exists |v:Request,s:Seq<int>,z:u64|
        v.x==x && v.work.y==y && v.positive==p && v.quotient==q && #[trigger] pair(t,i,s,v,z)),
        bodies(t,i,x,y,p,q) ==> ({
            let b=build(x,y,p,q);
            pair(t,i,table(b),b,answer(b))
        }),
{
    if bodies(t,i,x,y,p,q) {
        construct(x,y,p,q);
        let b=build(x,y,p,q);
        assert(pair(t,i,table(b),b,answer(b)));
    }
    if exists |v:Request,s:Seq<int>,z:u64|
        v.x==x && v.work.y==y && v.positive==p && v.quotient==q && #[trigger] pair(t,i,s,v,z) {
        let (v,s,z)=choose |v:Request,s:Seq<int>,z:u64|
            v.x==x && v.work.y==y && v.positive==p && v.quotient==q && #[trigger] pair(t,i,s,v,z);
        recover(t,m,n,i,v,s,z);
    }
}

}
