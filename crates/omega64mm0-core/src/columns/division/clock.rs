//! Construction and uniqueness of both MM0 bodies for resolved clock inputs.
//! Labels and the choice of proof stream belong to the caller.
use super::*;
use super::construct::{restore_input,restore_steps,seen,unseen,entry,entry_correct,same_word,same_run};
use super::construct::{replay_guard,replay_run,replay_word,replay_entry,row_matches,
    guard_word,run_matches,replay_columns,entry_matches};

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

// A round consumes the previous divisor, restored remainder and increment.
// The limit bounds the replay. Neither the length nor an answer is an input.
pub open spec fn append_round(d:Seq<Definition>,c:Clock)->Clock {
    let n=c.rounds.len();
    let a=if n==0 {c.x} else {c.rounds[n-1].y};
    let b=if n==0 {c.y} else {c.rounds[n-1].r[0]};
    let count=if n==0 {0u64} else {c.counts[n-1].value};
    if replay_guard(d,b,64)!=1 {c} else {
        Clock{x:c.x,y:c.y,
            rounds:c.rounds.push(replay_run(d,a,b)),
            guards:c.guards.push(Seq::new(65,|i:int|replay_guard(d,b,i))),
            counts:c.counts.push(replay_word(d,count,1,false))}
    }
}

pub open spec fn prefix(d:Seq<Definition>,x:u64,y:u64,k:int)->Clock
    decreases k,
{
    if k<=0 {Clock{x,y,rounds:seq![],guards:seq![],counts:seq![]}}
    else {append_round(d,prefix(d,x,y,k-1))}
}

pub open spec fn stopped(c:Clock)->bool {
    let n=c.rounds.len();
    n>0 && c.rounds[n-1].r[0]==0
}

pub open spec fn replay(d:Seq<Definition>,x:u64,y:u64)->Option<Clock> {
    let c=prefix(d,x,y,92);
    if stopped(c) {Some(c)} else {None}
}

spec fn first(c:Clock,n:int)->Clock {
    Clock{x:c.x,y:c.y,rounds:c.rounds.take(n),counts:c.counts.take(n),guards:c.guards.take(n)}
}

proof fn advance(t:Expected,d:Seq<Definition>,x:u64,y:u64,k:int)
    requires fixed_library(t,d),y>0,0<=k<ticks(x,y),
    ensures append_round(d,first(build_clock(x,y),k))==first(build_clock(x,y),k+1),
{
    let c=build_clock(x,y);
    let p=first(c,k);
    let w=c.rounds[k];
    construct(x,y);
    assert(clock_step(c,table(c),k));
    assert(transition(c,k));
    if k>0 {
        assert(transition(c,k-1));
        assert(p.rounds[k-1]==c.rounds[k-1]);
        assert(p.counts[k-1].value==k);
    }
    let (a,b)=state(x,y,k);
    assert(w==restore_input(a,b));
    restore_steps(a,b);
    guard_word(t,d,b);
    run_matches(t,d,w);
    replay_columns(t,d,k as u64,1,false);
    assert(c.guards[k]==super::construct::scan(b));
    assert(ext_equal(p.rounds.push(w),c.rounds.take(k+1)));
    assert(ext_equal(p.guards.push(c.guards[k]),c.guards.take(k+1)));
    assert(ext_equal(p.counts.push(c.counts[k]),c.counts.take(k+1)));
}

proof fn prefix_matches(t:Expected,d:Seq<Definition>,x:u64,y:u64,k:int)
    requires fixed_library(t,d),0<=k,
    ensures prefix(d,x,y,k)==if k<ticks(x,y) {first(build_clock(x,y),k)} else {build_clock(x,y)},
    decreases k,
{
    let c=build_clock(x,y);
    let n=ticks(x,y) as int;
    if k==0 {
        assert(ext_equal(c.rounds.take(0),Seq::<Run>::empty()));
        assert(ext_equal(c.guards.take(0),Seq::<Seq<int>>::empty()));
        assert(ext_equal(c.counts.take(0),Seq::<Word>::empty()));
        assert(prefix(d,x,y,0)==first(c,0));
    } else {
        prefix_matches(t,d,x,y,k-1);
        if k<=n {
            assert(y>0);
            advance(t,d,x,y,k-1);
            assert(prefix(d,x,y,k)==first(c,k));
        } else {
            if y>0 {
                construct(x,y);
                assert(transition(c,n-1));
                assert(c.rounds[n-1].r[0]==0);
            } else {assert(n==0);}
            guard_word(t,d,0);
            assert(append_round(d,c)==c);
        }
    }
    if k==n {
        assert(ext_equal(c.rounds.take(n),c.rounds));
        assert(ext_equal(c.guards.take(n),c.guards));
        assert(ext_equal(c.counts.take(n),c.counts));
        assert(first(c,n)==c);
    }
}

// In particular, a truncated transcript with a nonzero last
// remainder is not a completed clock even when all its columns check.
pub proof fn stopping_time(t:Expected,d:Seq<Definition>,x:u64,y:u64,k:int)
    requires fixed_library(t,d),0<=k,
    ensures stopped(prefix(d,x,y,k)) <==> (y>0 && ticks(x,y)<=k),
{
    prefix_matches(t,d,x,y,k);
    if y>0 {
        construct(x,y);
        let c=build_clock(x,y);
        if 0<k && k<ticks(x,y) {
            assert(transition(c,k-1));
            assert(first(c,k).rounds[k-1]==c.rounds[k-1]);
        }
    } else {assert(ticks(x,y)==0);}
}

// The reversed Fibonacci pair in tests/tick.mm0 attains the bound.
pub proof fn limit_attained(t:Expected,d:Seq<Definition>)
    requires fixed_library(t,d),
    ensures ({
        let x=7540113804746346429u64;
        let y=12200160415121876738u64;
        !stopped(prefix(d,x,y,91)) && stopped(prefix(d,x,y,92)) && ticks(x,y)==92
    }),
{
    let x=7540113804746346429u64;
    let y=12200160415121876738u64;
    assert(ticks(7540113804746346429u64,12200160415121876738u64)==92) by(compute_only);
    stopping_time(t,d,x,y,91);
    stopping_time(t,d,x,y,92);
}

pub proof fn replay_matches(t:Expected,d:Seq<Definition>,x:u64,y:u64)
    requires fixed_library(t,d),
    ensures replay(d,x,y)==if y>0 {Some(build_clock(x,y))} else {None},
{
    prefix_matches(t,d,x,y,92);
    stopping_time(t,d,x,y,92);
    clock_limit(x,y);
}

pub open spec fn replay_table(d:Seq<Definition>,c:Clock)->Seq<int> {
    Seq::new(20,|id:int| if exists |k:int| 0<=k<c.rounds.len() && #[trigger] clock_visit(c,k,id)
        {replay_entry(d,id)} else {-1int})
}

proof fn table_matches(t:Expected,d:Seq<Definition>,c:Clock)
    requires fixed_library(t,d),
    ensures replay_table(d,c)==table(c),
{
    let s=replay_table(d,c);
    assert forall |id:int| 0<=id<20 implies #[trigger] s[id]==table(c)[id] by {
        entry_matches(t,d,id);
    }
    assert(ext_equal(s,table(c)));
}

pub open spec fn replay_bodies(t:Expected,d:Seq<Definition>,i:int,x:u64,y:u64)->bool {
    match replay(d,x,y) {
        None=>false,
        Some(c)=>row_matches(t,i,counter(c),replay_table(d,c)),
    }
}

pub proof fn clock_routes(t:Expected,d:Seq<Definition>,refs:u64,x:u64,y:u64,z:u64)
    ->(r:([usize;64],[bool;20]))
    requires fixed_library(t,d),direct_slots(14,refs,y,z),y>0,
    ensures ({
        let c=build_clock(x,y);
        let v=counter(c);
        let s=table(c);
        &&& routed(d,v,s,r.0,r.1)
        &&& answer(v)==ticks(x,y)
        &&& forall |u:Expected| #[trigger] row_matches(u,0,v,s) ==>
            replay_bodies(u,d,0,x,y) && clock_pair(u,0,s,c,answer(v))
    }),
{
    construct(x,y);
    replay_matches(t,d,x,y);
    let c=build_clock(x,y);
    let s=table(c);
    table_matches(t,d,c);
    assert forall |j:int| 0<=j<20 && #[trigger] s[j]>=0 implies s[j]==replay_entry(d,j) by {
        assert(s[j]==replay_table(d,c)[j]);
    }
    let k=c.rounds.len()-1;
    assert(clock_step(c,s,k) && transition(c,k));
    last_routes(t,d,counter(c),s)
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

// Compare only the stated operands at this row. Their origin and the
// two labels are separate obligations of the caller.
pub proof fn replay_checked(t:Expected,m:Seq<u8>,i:int,x:u64,y:u64)
    -> (d:Seq<Definition>)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,t.rows@.len() as usize),crate::text::canonical_text(t),
        crate::reference::verified_prefix(t,m),
    ensures fixed_library(t,d),
        replay(d,x,y).is_some()==(y>0),
        replay_bodies(t,d,i,x,y) <==> bodies(t,i,x,y),
        replay_bodies(t,d,i,x,y) <==> (exists |a:Clock,s:Seq<int>,z:u64|
            a.x==x && a.y==y && #[trigger] clock_pair(t,i,s,a,z)),
        replay_bodies(t,d,i,x,y) ==> ({
            let c=replay(d,x,y).unwrap();
            let z=c.counts[c.counts.len()-1].value;
            &&& clock_pair(t,i,replay_table(d,c),c,z)
            &&& 1<=z<=92 && z==ticks(x,y) && z==c.rounds.len()
            &&& forall |k:int| 0<=k<c.rounds.len() ==> #[trigger] transition(c,k)
        }),
        forall |a:Clock,s:Seq<int>,z:u64| a.x==x && a.y==y && #[trigger] clock_pair(t,i,s,a,z)
            ==> replay(d,x,y)==Some(a) && s==replay_table(d,a) && z==a.counts[a.counts.len()-1].value,
{
    let d=choose |d:Seq<Definition>| #[trigger] fixed_library(t,d);
    let n=t.rows@.len() as usize;
    let c=build_clock(x,y);
    characterize(t,m,n,i,x,y);
    replay_matches(t,d,x,y);
    table_matches(t,d,c);
    if y>0 {
        construct(x,y);
        assert(transition(c,c.rounds.len()-1));
        assert(answer(counter(c))==ticks(x,y));
    }
    assert(replay_bodies(t,d,i,x,y) <==> bodies(t,i,x,y));
    assert forall |a:Clock,s:Seq<int>,z:u64| a.x==x && a.y==y && #[trigger] clock_pair(t,i,s,a,z)
        implies replay(d,x,y)==Some(a) && s==replay_table(d,a) && z==a.counts[a.counts.len()-1].value by {
        from_clock(t.source.0@,m,n,t,i,s,a,z);
        unique_chain(a,c,s,table(c));
    }
    d
}

}
