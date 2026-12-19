//! Construction and uniqueness of both MM0 bodies for resolved clock inputs.
//! Labels and the choice of proof stream belong to the caller.
use super::*;
use super::construct::{restore_input,restore_steps,seen,unseen,entry,entry_correct,same_word,same_run};

verus! {

// A slot's value is fixed by any visit. Prove that the operands
// determine every visit before comparing the two tables.
proof fn same_guard(a:Clock,b:Clock,k:int,j:int,s:Seq<int>,r:Seq<int>)
    requires transition(a,k),transition(b,k),0<=j<=64,
        a.rounds[k].y==b.rounds[k].y,
        guard(a.rounds[k].y,a.guards[k],s),guard(b.rounds[k].y,b.guards[k],r),
    ensures a.guards[k][j]==b.guards[k][j],
    decreases j,
{
    if j>0 {
        same_guard(a,b,k,j-1,s,r);
        assert(guard_step(a.rounds[k].y,a.guards[k],j-1));
        assert(guard_step(b.rounds[k].y,b.guards[k],j-1));
    }
}

spec fn chain(c:Clock,s:Seq<int>)->bool {
    &&& clock_links(c,s) && shape(s)
    &&& forall |i:int| 0<=i<c.rounds.len() ==> #[trigger] transition(c,i)
}

proof fn same_round(a:Clock,b:Clock,s:Seq<int>,r:Seq<int>,k:int)
    requires chain(a,s),chain(b,r),a.x==b.x,a.y==b.y,
        0<=k<a.rounds.len(),k<b.rounds.len(),
    ensures a.rounds[k]==b.rounds[k],a.counts[k]==b.counts[k],a.guards[k]==b.guards[k],
    decreases k,
{
    if k>0 {same_round(a,b,s,r,k-1);}
    assert(clock_step(a,s,k));
    assert(clock_step(b,r,k));
    assert(transition(a,k));
    assert(transition(b,k));
    same_run(a.rounds[k],b.rounds[k]);
    same_word(a.counts[k],b.counts[k]);
    assert forall |j:int| 0<=j<=64 implies #[trigger] a.guards[k][j]==b.guards[k][j] by {
        same_guard(a,b,k,j,s,r);
    }
    assert(ext_equal(a.guards[k],b.guards[k]));
}

proof fn visit_value(w:Word,s:Seq<int>,r:Seq<int>,id:int)
    requires 0<=id<20,shape(s),shape(r),visits(w,id),uses(w,s),uses(w,r),
    ensures s[id]==r[id],
{
    let i=choose |i:int| 0<=i<64 && #[trigger] index(w,i)==id;
    assert(s[index(w,i)]==outputs(w,i));
    assert(r[index(w,i)]==outputs(w,i));
}

proof fn used_value(a:Clock,s:Seq<int>,r:Seq<int>,id:int)
    requires clock_links(a,s),clock_links(a,r),shape(s),shape(r),0<=id<20,s[id]>=0,
    ensures s[id]==r[id],
{
    let k=choose |k:int| 0<=k<a.rounds.len() && #[trigger] clock_visit(a,k,id);
    assert(clock_step(a,s,k));
    assert(clock_step(a,r,k));
    let w=a.rounds[k];
    let g=a.guards[k];
    if visits_guard(w.y,g,id) {
        let j=choose |j:int| 0<=j<64 && #[trigger] guard_id(w.y,g,j)==id;
        assert(s[guard_id(w.y,g,j)]==g[j+1]);
        assert(r[guard_id(w.y,g,j)]==g[j+1]);
    } else if visits(a.counts[k],id) {
        visit_value(a.counts[k],s,r,id);
    } else {
        let i=choose |i:int| 0<=i<64 && visits(#[trigger] w.sub[i],id);
        assert(step(w,i));
        assert(uses(w.sub[i],s));
        assert(uses(w.sub[i],r));
        visit_value(w.sub[i],s,r,id);
    }
}

proof fn unique_chain(a:Clock,b:Clock,s:Seq<int>,r:Seq<int>)
    requires chain(a,s),chain(b,r),a.x==b.x,a.y==b.y,a.rounds.len()==b.rounds.len(),
    ensures a==b,s==r,
{
    assert forall |k:int| 0<=k<a.rounds.len() implies #[trigger] a.rounds[k]==b.rounds[k] by {
        same_round(a,b,s,r,k);
    }
    assert forall |k:int| 0<=k<a.counts.len() implies #[trigger] a.counts[k]==b.counts[k] by {
        same_round(a,b,s,r,k);
    }
    assert forall |k:int| 0<=k<a.guards.len() implies #[trigger] a.guards[k]==b.guards[k] by {
        same_round(a,b,s,r,k);
    }
    assert(ext_equal(a.rounds,b.rounds));
    assert(ext_equal(a.guards,b.guards));
    assert(ext_equal(a.counts,b.counts));
    assert(a==b);
    assert forall |id:int| 0<=id<20 implies #[trigger] s[id]==r[id] by {
        if s[id]>=0 {used_value(a,s,r,id);}
        else if r[id]>=0 {used_value(a,r,s,id);}
        else {assert(s[id]==-1 && r[id]==-1);}
    }
    assert(ext_equal(s,r));
}

pub proof fn identical(t:Expected,m:Seq<u8>,n:usize,i:int,s:Seq<int>,a:Clock,z:u64,
    u:Expected,p:Seq<u8>,h:usize,j:int,r:Seq<int>,b:Clock,w:u64)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,n),crate::text::canonical_text(t),clock_pair(t,i,s,a,z),
        crate::checked(u.source.0@,p,h),crate::text::canonical_text(u),clock_pair(u,j,r,b,w),
        a.x==b.x,a.y==b.y,
    ensures z==w,s==r,a==b,
        t.rows@[2*i].0@==u.rows@[2*j].0@,
        t.rows@[2*i+1].0@==u.rows@[2*j+1].0@,
{
    from_clock(t.source.0@,m,n,t,i,s,a,z);
    from_clock(u.source.0@,p,h,u,j,r,b,w);

    unique_chain(a,b,s,r);
    crate::text::same_genesis(t,u);
    assert(prefix_names(t,u));
    assert(t.names@[2].0@==u.names@[2].0@);
    same_entries(t,u,s,0);
    let last=a.rounds.len()-1;
    assert(transition(a,last));
    assert(clock_step(a,s,last));
    same_bits(t,u,counter(a),z,0);
}

pub open spec fn state(x:u64,y:u64,k:int)->(u64,u64)
    decreases k,
{
    if k<=0 {(x,y)} else {
        let (a,b)=state(x,y,k-1);
        (b,if b==0 {0u64} else {(a%b) as u64})
    }
}

proof fn remaining(x:u64,y:u64,k:int)
    requires 0<=k<=ticks(x,y),
    ensures ({
        let (a,b)=state(x,y,k);
        &&& ticks(a,b)+k==ticks(x,y)
        &&& (b==0)==(k==ticks(x,y))
    }),
    decreases k,
{
    if k>0 {
        remaining(x,y,k-1);
        let (a,b)=state(x,y,k-1);
        assert(b>0 && ticks(a,b)==1+ticks(b,(a%b) as u64));
    }
    let (a,b)=state(x,y,k);
    assert((b==0)==(ticks(a,b)==0));
}

pub open spec fn build_clock(x:u64,y:u64)->Clock {
    let n=ticks(x,y);
    Clock{x,y,
        rounds:Seq::new(n,|k:int| {
            let (a,b)=state(x,y,k);
            restore_input(a,b)
        }),
        counts:Seq::new(n,|k:int|canonical(k as u64,1,false)),
        guards:Seq::new(n,|k:int|Seq::new(65,|j:int|
            if seen(state(x,y,k).1,j) {1int} else {0int}))}
}

pub open spec fn table(c:Clock)->Seq<int> {
    Seq::new(20,|id:int| if exists |k:int| 0<=k<c.rounds.len() && #[trigger] clock_visit(c,k,id)
        {entry(id)} else {-1int})
}

proof fn present(c:Clock,k:int,id:int)
    requires 0<=k<c.rounds.len(),0<=id<20,clock_visit(c,k,id),
    ensures table(c)[id]==entry(id),
{
}

proof fn word_in_table(c:Clock,k:int,w:Word)
    requires 0<=k<c.rounds.len(),w==canonical(w.left,w.right,w.sub),
        w==c.counts[k] || (exists |i:int|0<=i<64 && #[trigger] c.rounds[k].sub[i]==w),
    ensures uses(w,table(c)),result(w),
{
    all_inputs(w.left,w.right,w.sub);
    assert forall |j:int| 0<=j<64 implies table(c)[#[trigger] index(w,j)]==outputs(w,j) by {
        let id=index(w,j);
        assert(encoded(w,j));
        assert(visits(w,id));
        if w!=c.counts[k] {
            let i=choose |i:int|0<=i<64 && #[trigger] c.rounds[k].sub[i]==w;
            assert(visits(c.rounds[k].sub[i],id));
        }
        present(c,k,id);
    }
}

proof fn guard_in_table(c:Clock,k:int)
    requires 0<=k<c.rounds.len(),c.rounds[k].y>0,
        c.guards[k]==Seq::new(65,|j:int|if seen(c.rounds[k].y,j) {1int} else {0int}),
    ensures guard(c.rounds[k].y,c.guards[k],table(c)),
{
    let y=c.rounds[k].y;
    let g=c.guards[k];
    if !seen(y,64) {
        unseen(y,64);
        bound(y,64);
    }
    assert forall |j:int| 0<=j<64 implies table(c)[#[trigger] guard_id(y,g,j)]==g[j+1] by {
        let id=guard_id(y,g,j);
        assert(visits_guard(y,g,id));
        present(c,k,id);
        assert(seen(y,j+1)==(seen(y,j) || digit(y as int,j)==1));
    }
}

proof fn wiring(x:u64,y:u64,k:int)
    requires y>0,0<=k<ticks(x,y),
    ensures clock_step(build_clock(x,y),table(build_clock(x,y)),k),
        (build_clock(x,y).rounds[k].r[0]==0)==(k+1==ticks(x,y)),
{
    clock_limit(x,y);
    remaining(x,y,k);
    let c=build_clock(x,y);
    let s=table(c);
    let (a,b)=state(x,y,k);
    let w=c.rounds[k];
    assert(w==restore_input(a,b));
    restore_steps(a,b);
    guard_in_table(c,k);
    assert forall |i:int| 0<=i<64 implies #[trigger] step(w,i) && uses(w.sub[i],s) by {
        word_in_table(c,k,w.sub[i]);
    }
    word_in_table(c,k,c.counts[k]);
    if k>0 {
        remaining(x,y,k-1);
        let (p,q)=state(x,y,k-1);
        assert(c.rounds[k-1]==restore_input(p,q));
        all_inputs((k-1) as u64,1,false);
        assert(c.counts[k-1].value==k);
    }
    remaining(x,y,k+1);
    assert(state(x,y,k+1).1==w.r[0]);
}

proof fn connect(x:u64,y:u64)
    requires y>0,
    ensures clock_links(build_clock(x,y),table(build_clock(x,y))),shape(table(build_clock(x,y))),
{
    let c=build_clock(x,y);
    let s=table(c);
    assert forall |k:int| 0<=k<c.rounds.len() implies #[trigger] clock_step(c,s,k) by {
        wiring(x,y,k);
    }
    assert(ticks(x,y)>0);
    wiring(x,y,c.rounds.len()-1);
    assert forall |id:int| 0<=id<20 && #[trigger] s[id]>=0 implies exists |k:int|
        0<=k<c.rounds.len() && #[trigger] clock_visit(c,k,id) by {}
}

// The constructor takes no expected answer, proof, or wiring.
pub proof fn construct(x:u64,y:u64)
    requires y>0,
    ensures ({
        let c=build_clock(x,y);
        let s=table(c);
        &&& c.x==x && c.y==y && c.rounds.len()==ticks(x,y) && 1<=ticks(x,y)<=92
        &&& clock_links(c,s) && shape(s)
        &&& forall |k:int| 0<=k<c.rounds.len() ==> #[trigger] transition(c,k)
    }),
{
    connect(x,y);
    clock_limit(x,y);
    let c=build_clock(x,y);
    let s=table(c);
    assert forall |id:int| 0<=id<20 implies #[trigger] correct(s,id) by {
        if s[id]>=0 {
            assert(s[id]==entry(id));
            if id<16 {entry_correct(id);}
        }
    }
    assert forall |k:int| 0<=k<c.rounds.len() implies #[trigger] transition(c,k) by {
        clock_prefix(c,s,k);
    }
}

// Compare the two actual theorem bodies. Names still bind the row and
// the original operands at the receiver.
pub open spec fn bodies(t:Expected,i:int,x:u64,y:u64)->bool {
    let c=build_clock(x,y);
    &&& y>0 && 0<=i && 2*i+1<t.rows@.len()
    &&& t.rows@[2*i].0@==call_text(t,2,bits(t,counter(c),ticks(x,y) as u64,0))
    &&& t.rows@[2*i+1].0@==call_text(t,2,entries(t,table(c),0))
}

pub proof fn characterize(t:Expected,m:Seq<u8>,n:usize,i:int,x:u64,y:u64)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,n),crate::text::canonical_text(t),
    ensures bodies(t,i,x,y) <==> (exists |a:Clock,s:Seq<int>,z:u64|
        a.x==x && a.y==y && #[trigger] clock_pair(t,i,s,a,z)),
        bodies(t,i,x,y) ==> clock_pair(t,i,table(build_clock(x,y)),build_clock(x,y),ticks(x,y) as u64),
{
    let c=build_clock(x,y);
    if y>0 {construct(x,y);}
    if bodies(t,i,x,y) {
        assert(clock_pair(t,i,table(c),c,ticks(x,y) as u64));
    }
    if exists |a:Clock,s:Seq<int>,z:u64| a.x==x && a.y==y && #[trigger] clock_pair(t,i,s,a,z) {
        let (a,s,z)=choose |a:Clock,s:Seq<int>,z:u64|
            a.x==x && a.y==y && #[trigger] clock_pair(t,i,s,a,z);
        from_clock(t.source.0@,m,n,t,i,s,a,z);
        unique_chain(a,c,s,table(c));
    }
}

}
