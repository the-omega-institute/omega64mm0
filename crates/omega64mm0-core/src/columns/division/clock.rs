//! Determinism of the two MM0 bodies for the same resolved clock input.
//! Labels and the choice of proof stream belong to the caller.
use super::*;

verus! {

// A slot's value is fixed by any visit. Prove that the operands
// determine every visit before comparing the two tables.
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

proof fn same_word(a:Word,b:Word)
    requires links(a),links(b),valid_word(a),valid_word(b),
        a.sub==b.sub,a.left==b.left,a.right==b.right,a.value==b.value,
    ensures a==b,
{
    assert forall |j:int| 0<=j<=64 implies #[trigger] a.flags[j]==b.flags[j] by {
        same_flags(a,b,j);
    }
    assert(ext_equal(a.flags,b.flags));
}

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

proof fn same_run(a:Run,b:Run)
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

}
