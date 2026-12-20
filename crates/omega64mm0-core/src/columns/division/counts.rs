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
    &&& forall |j:int| 0<=j<20 && #[trigger] s[j]>=0 ==> touched(p,j)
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
        t==checked_output(target,mmb,n,row),
        p==build(p.op,p.x),s==table(p),bodies(u,row,p.op,p.x),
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
    let b=build(p.op,p.x);
    assert forall |k:int| 0<=k<m implies #[trigger] p.words[k]==b.words[k] by {
        recover_word(p,s,k);
    }
    assert(ext_equal(p.words,b.words));
    assert forall |id:int| 0<=id<20 implies #[trigger] s[id]==table(p)[id] by {
        precise(p,s,id);
    }
    assert(ext_equal(s,table(p)));
}

pub open spec fn domain(op:u64,x:u64)->bool {
    op==4 || op==6 || (op==17 && x<64)
}

pub open spec fn amount(op:u64,x:u64,k:int)->int {
    if op==6 {construct::entry(union_id(x,k))}
    else {digit(x as int,if op==4 {k} else {k+3})}
}

pub open spec fn balance(op:u64,x:u64,k:int)->int {
    tally(op,x,k)+(if op==6 {30-k} else {0int})
}

pub open spec fn build(op:u64,x:u64)->Path {
    Path{op,x,words:Seq::new(size(op) as nat,|k:int|
        canonical(balance(op,x,k) as u64,amount(op,x,k) as u64,op==6))}
}

pub open spec fn touched(p:Path,id:int)->bool {
    exists |k:int| 0<=k<size(p.op) && (visits(#[trigger] p.words[k],id)
        || (p.op==6 && union_id(p.x,k)==id))
}

pub open spec fn table(p:Path)->Seq<int> {
    Seq::new(20,|id:int|if touched(p,id) {construct::entry(id)} else {-1int})
}

proof fn change(op:u64,x:u64,k:int)
    requires domain(op,x),0<=k<size(op),
    ensures 0<=amount(op,x,k)<=1,
        balance(op,x,k+1)==balance(op,x,k)+signed(op==6,amount(op,x,k)),
        0<=tally(op,x,k+1)<=k+1,
    decreases k,
{
    if k>0 {change(op,x,k-1);}
    assert(0<=tally(op,x,k)<=k);
    if op==6 {
        assert(high(x as int,2*k+1)==high(x as int,2*k)/2);
        assert((union_id(x,k)==16)==(high(x as int,2*k)%4==0));
        assert(tally(op,x,k+1)==tally(op,x,k)+(if union_id(x,k)==16 {1int} else {0int}));
    } else {
        assert(0<=amount(op,x,k)<=1);
        assert(tally(op,x,k+1)==tally(op,x,k)+amount(op,x,k));
    }
}

proof fn build_word(op:u64,x:u64,k:int)
    requires domain(op,x),0<=k<size(op),
    ensures ({
        let w=build(op,x).words[k];
        &&& w.left==balance(op,x,k) && w.right==amount(op,x,k)
        &&& w.value==balance(op,x,k+1) && w.flags[64]==0
        &&& result(w) && links(w) && valid_word(w)
    }),
{
    change(op,x,k);
    if k>0 {change(op,x,k-1);}
    let w=build(op,x).words[k];
    all_inputs(w.left,w.right,w.sub);
    assert(w==canonical(w.left,w.right,w.sub));
    assert(0<=balance(op,x,k+1)<=64);
    assert(w.flags[64]==0 || w.flags[64]==1);
    assert forall |j:int| 0<=j<64 implies #[trigger] equation(w,j) by {
        assert(encoded(w,j));
        column_identity(digit(w.left as int,j),digit(w.right as int,j),w.flags[j],w.sub);
    }
}

proof fn wire_input(op:u64,x:u64,k:int)
    requires domain(op,x),0<=k<size(op),
    ensures wire(build(op,x),table(build(op,x)),k),
{
    let p=build(op,x);
    let s=table(p);
    let w=p.words[k];
    build_word(op,x,k);
    if k>0 {build_word(op,x,k-1);}
    if op==6 {
        assert(16<=union_id(x,k)<20);
        assert(touched(p,union_id(x,k)));
    }
    all_inputs(w.left,w.right,w.sub);
    assert forall |j:int| 0<=j<64 implies s[#[trigger] index(w,j)]==outputs(w,j) by {
        assert(encoded(w,j));
        assert(visits(w,index(w,j)));
        assert(touched(p,index(w,j)));
    }
}

pub proof fn construct_path(op:u64,x:u64)
    requires domain(op,x),
    ensures ({
        let p=build(op,x);
        &&& wiring(p,table(p)) && shape(table(p))
        &&& p.words[size(op)-1].value==tally(op,x,size(op))
        &&& forall |k:int| 0<=k<size(op) ==> result(#[trigger] p.words[k])
            && p.words[k].flags[64]==0 && p.words[k].value==balance(op,x,k+1)
    }),
{
    let p=build(op,x);
    let s=table(p);
    assert forall |k:int| 0<=k<size(op) implies #[trigger] wire(p,s,k) by {
        wire_input(op,x,k);
    }
    assert forall |k:int| 0<=k<size(op) implies result(#[trigger] p.words[k])
        && p.words[k].flags[64]==0 && p.words[k].value==balance(op,x,k+1) by {
        build_word(op,x,k);
    }
    build_word(op,x,size(op)-1);
    assert forall |j:int| 0<=j<20 && #[trigger] s[j]>=0 implies touched(p,j) by {}
}

proof fn recover_word(p:Path,s:Seq<int>,k:int)
    requires wiring(p,s),shape(s),0<=k<size(p.op),
        forall |id:int| 0<=id<20 ==> #[trigger] correct(s,id),
        forall |j:int| 0<=j<size(p.op) ==> result(#[trigger] p.words[j]),
    ensures p.words[k]==build(p.op,p.x).words[k],
{
    let w=p.words[k];
    assert(wire(p,s,k));
    if k>0 {prefix(p,s,k);}
    prefix(p,s,k+1);
    if p.op==6 {
        assert(s[union_id(p.x,k)]==w.right);
        zero_pair(p.x,k,s);
        assert(correct(s,union_id(p.x,k)));
    }
    checked_word(w,s);
    build_word(p.op,p.x,k);
    construct::same_word(w,build(p.op,p.x).words[k]);
}

proof fn precise(p:Path,s:Seq<int>,id:int)
    requires wiring(p,s),shape(s),0<=id<20,correct(s,id),
    ensures s[id]==table(p)[id],
{
    if touched(p,id) {
        let k=choose |k:int| 0<=k<size(p.op) && (visits(#[trigger] p.words[k],id)
            || (p.op==6 && union_id(p.x,k)==id));
        assert(wire(p,s,k));
        if visits(p.words[k],id) {
            let w=p.words[k];
            let j=choose |j:int| 0<=j<64 && #[trigger] index(w,j)==id;
            assert(s[index(w,j)]==outputs(w,j));
            assert(w.flags[j+1]>=0);
        }
        assert(s[id]>=0);
        if id<16 {
            construct::entry_correct(id);
            assert(0<=construct::entry(id)<4);
        }
        assert(s[id]==construct::entry(id));
    } else {
        assert(s[id]==-1);
    }
}

pub open spec fn bodies(t:Expected,i:int,op:u64,x:u64)->bool {
    let p=build(op,x);
    let z=tally(op,x,size(op)) as u64;
    &&& domain(op,x) && 0<=i && 2*i+1<t.rows@.len()
    &&& t.rows@[2*i].0@==call_text(t,2,bits(t,last(p),z,0))
    &&& t.rows@[2*i+1].0@==call_text(t,2,entries(t,table(p),0))
}

pub proof fn characterize(t:Expected,m:Seq<u8>,n:usize,i:int,op:u64,x:u64)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,n),crate::text::canonical_text(t),
    ensures bodies(t,i,op,x) <==> (exists |p:Path,s:Seq<int>,z:u64|
        p.op==op && p.x==x && #[trigger] pair(t,i,s,p,z)),
        bodies(t,i,op,x) ==> ({
            let b=build(op,x);
            pair(t,i,table(b),b,tally(op,x,size(op)) as u64)
        }),
{
    if bodies(t,i,op,x) {
        construct_path(op,x);
        let b=build(op,x);
        assert(pair(t,i,table(b),b,tally(op,x,size(op)) as u64));
    }
    if exists |p:Path,s:Seq<int>,z:u64| p.op==op && p.x==x && #[trigger] pair(t,i,s,p,z) {
        let (p,s,z)=choose |p:Path,s:Seq<int>,z:u64|
            p.op==op && p.x==x && #[trigger] pair(t,i,s,p,z);
        from_pair(t.source.0@,m,n,t,i,s,p,z);
    }
}

// Reconstruct each update from the original bits and the selected MM0 heads.
// The receiver supplies the opcode and resolves the original input reference.
pub open spec fn scan(d:Seq<Definition>,op:u64,x:u64,n:int)->Seq<Word>
    decreases n,
{
    if n<=0 {seq![]} else {
        let k=n-1;
        let prev=scan(d,op,x,k);
        let left=if k>0 {prev[k-1].value} else if op==6 {30u64} else {0u64};
        let right=if op==6 {construct::replay_entry(d,union_id(x,k))}
            else {digit(x as int,if op==4 {k} else {k+3})};
        prev.push(construct::replay_word(d,left,right as u64,op==6))
    }
}

pub open spec fn replay(d:Seq<Definition>,op:u64,x:u64)->Option<Path> {
    if domain(op,x) {Some(Path{op,x,words:scan(d,op,x,size(op))})} else {None}
}

proof fn scan_matches(t:Expected,d:Seq<Definition>,op:u64,x:u64,n:int)
    requires fixed_library(t,d),domain(op,x),0<=n<=size(op),
    ensures scan(d,op,x,n)==build(op,x).words.take(n),
    decreases n,
{
    let w=build(op,x).words;
    if n==0 {
        assert(ext_equal(w.take(0),Seq::<Word>::empty()));
    } else {
        let k=n-1;
        scan_matches(t,d,op,x,k);
        build_word(op,x,k);
        let prev=scan(d,op,x,k);
        if k>0 {
            build_word(op,x,k-1);
            assert(prev[k-1].value==balance(op,x,k));
        }
        if op==6 {
            assert(16<=union_id(x,k)<20);
            construct::entry_matches(t,d,union_id(x,k));
        }
        construct::replay_columns(t,d,w[k].left,w[k].right,op==6);
        assert(w[k]==canonical(w[k].left,w[k].right,op==6));
        assert(ext_equal(prev.push(w[k]),w.take(n)));
    }
}

pub open spec fn replay_table(d:Seq<Definition>,p:Path)->Seq<int> {
    Seq::new(20,|j:int|if touched(p,j) {construct::replay_entry(d,j)} else {-1int})
}

pub proof fn replay_matches(t:Expected,d:Seq<Definition>,op:u64,x:u64)
    requires fixed_library(t,d),
    ensures replay(d,op,x)==if domain(op,x) {Some(build(op,x))} else {None},
        domain(op,x) ==> replay_table(d,build(op,x))==table(build(op,x)),
{
    if domain(op,x) {
        let p=build(op,x);
        scan_matches(t,d,op,x,size(op));
        assert(ext_equal(p.words.take(size(op)),p.words));
        let s=replay_table(d,p);
        assert forall |j:int| 0<=j<20 implies #[trigger] s[j]==table(p)[j] by {
            if touched(p,j) {construct::entry_matches(t,d,j);}
        }
        assert(ext_equal(s,table(p)));
    }
}

pub open spec fn replay_bodies(t:Expected,d:Seq<Definition>,i:int,op:u64,x:u64)->bool {
    match replay(d,op,x) {
        None=>false,
        Some(p)=>construct::row_matches(t,i,last(p),replay_table(d,p)),
    }
}

// The masks supplied to table_source are determined before printing,
// including the union slots that eyes uses to inspect two input bits.
pub proof fn count_routes(t:Expected,d:Seq<Definition>,op:u64,refs:u64,x:u64,y:u64,z:u64)
    ->(r:([usize;64],[bool;20]))
    requires fixed_library(t,d),domain(op,x),refs<2,y==0,z==0,
    ensures ({
        let p=build(op,x);
        let v=last(p);
        let s=table(p);
        &&& routed(d,v,s,r.0,r.1)
        &&& answer(v)==tally(op,x,size(op))
        &&& forall |u:Expected| #[trigger] construct::row_matches(u,0,v,s) ==>
            replay_bodies(u,d,0,op,x) && pair(u,0,s,p,answer(v))
    }),
{
    let p=build(op,x);
    let s=table(p);
    construct_path(op,x);
    build_word(op,x,size(op)-1);
    replay_matches(t,d,op,x);
    assert forall |j:int| 0<=j<20 && #[trigger] s[j]>=0 implies s[j]==construct::replay_entry(d,j) by {
        assert(s[j]==replay_table(d,p)[j]);
    }
    routes(d,last(p),s)
}

pub proof fn replay_checked(t:Expected,m:Seq<u8>,i:int,op:u64,x:u64)
    -> (d:Seq<Definition>)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,t.rows@.len() as usize),crate::text::canonical_text(t),
        crate::reference::verified_prefix(t,m),
    ensures fixed_library(t,d),
        replay(d,op,x).is_some()==domain(op,x),
        replay_bodies(t,d,i,op,x) <==> bodies(t,i,op,x),
        replay_bodies(t,d,i,op,x) <==> (exists |p:Path,s:Seq<int>,z:u64|
            p.op==op && p.x==x && #[trigger] pair(t,i,s,p,z)),
        replay_bodies(t,d,i,op,x) ==> ({
            let p=replay(d,op,x).unwrap();
            let z=answer(last(p));
            &&& pair(t,i,replay_table(d,p),p,z)
            &&& z==tally(op,x,size(op)) && z==checked_output(t.source.0@,m,t.rows@.len() as usize,i)
            &&& forall |k:int| 0<=k<size(op) ==> result(#[trigger] p.words[k])
                && p.words[k].flags[64]==0 && p.words[k].value==balance(op,x,k+1)
        }),
        forall |p:Path,s:Seq<int>,z:u64| p.op==op && p.x==x && #[trigger] pair(t,i,s,p,z)
            ==> replay(d,op,x)==Some(p) && s==replay_table(d,p) && z==answer(last(p)),
{
    let d=choose |d:Seq<Definition>| #[trigger] fixed_library(t,d);
    let n=t.rows@.len() as usize;
    characterize(t,m,n,i,op,x);
    replay_matches(t,d,op,x);
    let p=build(op,x);
    if domain(op,x) {construct_path(op,x);}
    assert(replay_bodies(t,d,i,op,x) <==> bodies(t,i,op,x));
    if bodies(t,i,op,x) {
        from_pair(t.source.0@,m,n,t,i,table(p),p,answer(last(p)));
    }
    assert forall |q:Path,s:Seq<int>,z:u64| q.op==op && q.x==x && #[trigger] pair(t,i,s,q,z)
        implies replay(d,op,x)==Some(q) && s==replay_table(d,q) && z==answer(last(q)) by {
        from_pair(t.source.0@,m,n,t,i,s,q,z);
    }
    d
}

proof fn low_digits(x:u64,k:int)
    requires 0<=k<60,
    ensures digit(x as int,k)==digit((x as int)%radix(60),k),
        high(x as int,k)==high((x as int)%radix(60),k)+radix(60-k)*((x as int)/radix(60)),
    decreases k,
{
    let r=(x as int)%radix(60);
    let q=(x as int)/radix(60);
    if k==0 {
        assert(radix(60)==1152921504606846976int) by(compute_only);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int,radix(60));
        assert(x==r+radix(60)*q);
    } else {
        low_digits(x,k-1);
        let a=high(r,k-1);
        assert(radix(61-k)*q==2*(radix(60-k)*q)) by(nonlinear_arith)
            requires radix(61-k)==2*radix(60-k);
        lemma_fundamental_div_mod_converse(high(x as int,k-1),2,a/2+radix(60-k)*q,a%2);
    }
    assert(high(x as int,k)==high(r,k)+radix(60-k)*q);
    assert(radix(60-k)*q==2*(radix(59-k)*q)) by(nonlinear_arith)
        requires radix(60-k)==2*radix(59-k);
    let b=high(r,k);
    lemma_fundamental_div_mod_converse(high(x as int,k),2,b/2+radix(59-k)*q,b%2);
}

proof fn same_union(x:u64,y:u64,k:int)
    requires (x as int)%radix(60)==(y as int)%radix(60),0<=k<30,
    ensures union_id(x,k)==union_id(y,k),
{
    low_digits(x,2*k);
    low_digits(y,2*k);
    low_digits(x,2*k+1);
    low_digits(y,2*k+1);
}

pub open spec fn same_projection(op:u64,x:u64,y:u64)->bool {
    (op==6 && (x as int)%radix(60)==(y as int)%radix(60))
    || (op==17 && x<64 && y<64 && x/8==y/8)
}

proof fn projected_scan(d:Seq<Definition>,op:u64,x:u64,y:u64,n:int)
    requires same_projection(op,x,y),0<=n<=size(op),
    ensures scan(d,op,x,n)==scan(d,op,y,n),
    decreases n,
{
    if n>0 {
        projected_scan(d,op,x,y,n-1);
        if op==6 {same_union(x,y,n-1);}
        else {
            reveal_with_fuel(high,6);
            assert(digit(x as int,n+2)==digit(y as int,n+2));
        }
    }
}

proof fn keep_slot(p:Path,q:Path,j:int)
    requires p.op==q.op,same_projection(p.op,p.x,q.x),p.words==q.words,touched(p,j),
    ensures touched(q,j),
{
    let k=choose |k:int| 0<=k<size(p.op) && (visits(#[trigger] p.words[k],j)
        || (p.op==6 && union_id(p.x,k)==j));
    if p.op==6 {same_union(p.x,q.x,k);}
    assert(q.words[k]==p.words[k]);
}

// The projection preserves the entire proof body, including the entries
// visited by eyes. It cannot identify the discarded bits or their source.
pub proof fn projection(t:Expected,d:Seq<Definition>,i:int,op:u64,x:u64,y:u64)
    requires same_projection(op,x,y),
    ensures ({
        let p=replay(d,op,x).unwrap();
        let q=replay(d,op,y).unwrap();
        &&& p.words==q.words
        &&& replay_table(d,p)==replay_table(d,q)
        &&& replay_bodies(t,d,i,op,x)==replay_bodies(t,d,i,op,y)
    }),
{
    projected_scan(d,op,x,y,size(op));
    let p=replay(d,op,x).unwrap();
    let q=replay(d,op,y).unwrap();
    let a=replay_table(d,p);
    let b=replay_table(d,q);
    assert forall |j:int| 0<=j<20 implies #[trigger] a[j]==b[j] by {
        if touched(p,j) {keep_slot(p,q,j);}
        if touched(q,j) {keep_slot(q,p,j);}
    }
    assert(ext_equal(a,b));
    assert(last(p)==last(q));
}
}
