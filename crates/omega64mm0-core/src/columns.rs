//! Proofs over the declarations and boards of a checked MM0B file.
//! This module is erased. No word arithmetic runs in the verifier.
use crate::conversion::{expand, App, Definition, VAR};
use crate::file::{complete_library, conclusion_at};
use crate::text::Expected;
use vstd::prelude::*;

pub mod boards;
pub mod inline_product;
pub mod division;

verus! {

// Symbol numbers include the three primitive terms. Each declaration can
// only refer to the prefix ending immediately before its own symbol.
pub open spec fn head(d:Seq<Definition>,id:int) -> Option<usize> {
    let b=d[id-3];
    expand(d.take(id-3),b.arena,b.vars,b.root as int)
}

pub open spec fn leaf(a:Seq<App>,i:int,v:int)->bool {
    &&& 0<=i<a.len() && a[i].id==v
    &&& a[i].args@.len()==0
}

pub open spec fn binary(a:Seq<App>,i:int,h:int,x:int,y:int)->bool {
    &&& 0<=x<i && 0<=y<i && i<a.len()
    &&& a[i].id==h && a[i].args@.len()==2
    &&& a[i].args@[0]==x && a[i].args@[1]==y
}

pub open spec fn selector(b:Definition,bit:int)->bool {
    &&& b.vars==2
    &&& b.root==bit && leaf(b.arena,bit,VAR as int)
}

pub open spec fn bit_table(b:Definition,bit:int)->bool {
    &&& b.vars==2
    &&& leaf(b.arena,0,VAR as int) && leaf(b.arena,1,VAR as int)
    &&& binary(b.arena,b.root as int,3+bit,0,1)
}

pub open spec fn compose(b:Definition,s:int,f:int)->bool {
    let a=b.arena;
    let args=a[b.root as int].args@;
    let l=args[0] as int;
    let r=args[1] as int;
    &&& b.vars==4
    &&& forall |i:int| 0<=i<4 ==> #[trigger] leaf(a,i,VAR as int)
    &&& binary(a,b.root as int,s,l,r)
    &&& binary(a,l,f,0,1) && binary(a,r,f,2,3)
}

// Literal low/high wiring in the fixed MM0 declaration order.
pub open spec fn sum_wire(k:int)->int {
    if k==1 || k==2 || k==4 || k==7 {1} else {0}
}
pub open spec fn flag_wire(k:int,sub:bool)->int {
    if sub {
        if k==1 || k==2 || k==3 || k==7 {1} else {0}
    } else {
        if k==3 || k==5 || k==6 || k==7 {1} else {0}
    }
}
pub open spec fn flag_id(k:int,sub:bool)->int { (if sub {97int} else {105int})+k }
pub open spec fn pair_id(k:int,sub:bool)->int { (if sub {121int} else {113int})+k }

pub open spec fn column_defs(d:Seq<Definition>,k:int,sub:bool)->bool {
    &&& bit_table(d[89+k-3],sum_wire(k))
    &&& bit_table(d[flag_id(k,sub)-3],flag_wire(k,sub))
    &&& compose(d[pair_id(k,sub)-3],89+k,flag_id(k,sub))
}
pub open spec fn tables(d:Seq<Definition>)->bool {
    &&& d.len()>=126 && selector(d[0],0) && selector(d[1],1)
    &&& forall |k:int,sub:bool| 0<=k<8 ==> #[trigger] column_defs(d,k,sub)
}

proof fn bit_head(d:Seq<Definition>,id:int,v:int)
    requires 5<=id<d.len()+3, 0<=v<2, selector(d[v],v), bit_table(d[id-3],v),
    ensures head(d,id)==Some(v as usize),
{
    let b=d[id-3];
    let prefix=d.take(id-3);
    let p=prefix[v];
    assert(p==d[v]);
    crate::conversion::formal_marker();
    assert(expand(prefix.take(v),p.arena,p.vars,p.root as int)==Some(v as usize));
    assert(expand(prefix,b.arena,2,v)==Some(v as usize));
    assert(expand(prefix,b.arena,2,b.root as int)==Some(v as usize));
}

proof fn compose_head(d:Seq<Definition>,id:int,s:int,f:int,z:int,c:int)
    requires 3<=s<id<d.len()+3,id<129, 3<=f<id,
        d[s-3].vars==2, d[f-3].vars==2, compose(d[id-3],s,f),
        0<=z<2, 0<=c<2, head(d,s)==Some(z as usize), head(d,f)==Some(c as usize),
    ensures head(d,id)==Some((2*z+c) as usize),
{
    let b=d[id-3];
    let a=b.arena;
    let prefix=d.take(id-3);
    assert(ext_equal(prefix.take(s-3),d.take(s-3)));
    assert(ext_equal(prefix.take(f-3),d.take(f-3)));
    let j=a[b.root as int].args@[z] as int;
    assert(binary(a,j,f,2*z,2*z+1));
    assert(leaf(a,2*z+c,VAR as int));
    crate::conversion::formal_marker();
    assert(expand(prefix,a,4,2*z+c)==Some((2*z+c) as usize));
    assert(expand(prefix,a,4,j)==Some((2*z+c) as usize));
    assert(expand(prefix,a,4,b.root as int)==Some((2*z+c) as usize));
}

pub proof fn table_entry(d:Seq<Definition>,k:int,sub:bool)
    requires tables(d),0<=k<8,
    ensures head(d,pair_id(k,sub))==Some((2*sum_wire(k)+flag_wire(k,sub)) as usize),
{
    assert(column_defs(d,k,sub));
    let z=sum_wire(k);
    let c=flag_wire(k,sub);
    bit_head(d,89+k,z);
    bit_head(d,flag_id(k,sub),c);
    compose_head(d,pair_id(k,sub),89+k,flag_id(k,sub),z,c);
}

pub open spec fn signed(sub:bool,x:int)->int {if sub {-x} else {x}}

pub proof fn column_identity(x:int,y:int,i:int,sub:bool)
    requires 0<=x<2,0<=y<2,0<=i<2,
    ensures ({
        let k=4*x+2*y+i;
        x+signed(sub,y+i)==sum_wire(k)+signed(sub,2*flag_wire(k,sub))
    }),
{
    let k=4*x+2*y+i;
    assert(0<=k<8);
}

// Weight and quotient for the remaining high digits, without machine overflow.
pub open spec fn radix(w:int)->int
    decreases w,
{
    if w<=0 {1} else {2*radix(w-1)}
}
pub open spec fn high(x:int,w:int)->int
    decreases w,
{
    if w<=0 {x} else {high(x,w-1)/2}
}
pub open spec fn digit(x:int,w:int)->int { high(x,w)%2 }

proof fn radix64()
    ensures radix(64)==18446744073709551616,
{
    assert(radix(64)==18446744073709551616) by(compute_only);
}

proof fn bound(x:u64,w:int)
    requires 0<=w<=64,
    ensures 0<=high(x as int,w)<radix(64-w),
    decreases w,
{
    if w==0 {radix64();}
    else {
        bound(x,w-1);
        assert(radix(64-(w-1))==2*radix(64-w));
    }
}

pub struct Word {
    pub left:u64,
    pub right:u64,
    pub sub:bool,
    pub value:u64,
    pub flags:Seq<int>,
}

pub open spec fn links(r:Word)->bool {
    &&& r.flags.len()==65 && r.flags[0]==0
    &&& forall |i:int| 0<=i<=64 ==> 0<= #[trigger] r.flags[i] <2
}

pub open spec fn inputs(r:Word,i:int)->int {
    4*digit(r.left as int,i)+2*digit(r.right as int,i)+r.flags[i]
}
pub open spec fn outputs(r:Word,i:int)->int {
    2*digit(r.value as int,i)+r.flags[i+1]
}

// One selected ok literal proves the requested pair. The three unselected
// arguments must be bad, so an all-ok replacement cannot certify a result.
pub open spec fn cell(a:Seq<App>,j:int,r:Word,i:int)->bool {
    let args=a[j].args@;
    &&& 0<=j<a.len() && a[j].id==pair_id(inputs(r,i),r.sub) && args.len()==4
    &&& forall |k:int| 0<=k<4 ==> ({
        let at=#[trigger] args[k] as int;
        at<j && leaf(a,at,if k==outputs(r,i){0int}else{1int})
    })
}

pub open spec fn wired(a:Seq<App>,e:usize,r:Word)->bool {
    &&& links(r)
    &&& e<a.len() && a[e as int].id==2 && a[e as int].args@.len()==64
    &&& forall |i:int| 0<=i<64 ==> #[trigger] cell(a,a[e as int].args@[i] as int,r,i)
}

pub open spec fn equation(r:Word,i:int)->bool {
    digit(r.left as int,i)+signed(r.sub,digit(r.right as int,i)+r.flags[i])
        ==digit(r.value as int,i)+signed(r.sub,2*r.flags[i+1])
}

proof fn cell_iff(d:Seq<Definition>,a:Seq<App>,j:int,r:Word,i:int)
    requires tables(d),links(r),0<=i<64,cell(a,j,r,i),
    ensures (expand(d,a,0,j)==Some(0usize))==encoded(r,i),
        encoded(r,i)==>equation(r,i),
{
    let k=inputs(r,i);
    let h=pair_id(k,r.sub);
    assert(0<=k<8);
    assert(column_defs(d,k,r.sub));
    table_entry(d,k,r.sub);
    column_identity(digit(r.left as int,i),digit(r.right as int,i),r.flags[i],r.sub);
    let z=sum_wire(k);
    let c=flag_wire(k,r.sub);
    let p=2*z+c;
    assert(0<=p<4);
    let child=a[j].args@[p] as int;
    assert(child<j);
    crate::conversion::formal_marker();
    assert(d[h-3].vars==4);
    assert(expand(d,a,0,j)==expand(d,a,0,child));
    if p==outputs(r,i){
        assert(leaf(a,child,0));
        assert(expand(d,a,0,child)==Some(0usize));
        assert(z==digit(r.value as int,i) && c==r.flags[i+1]);
    } else {
        assert(leaf(a,child,1));
        assert(expand(d,a,0,child)==Some(1usize));
    }
}

proof fn telescope(r:Word,i:int)
    requires links(r),0<=i<=64,forall |w:int| 0<=w<64 ==> #[trigger] equation(r,w),
    ensures high(r.left as int,i)+signed(r.sub,high(r.right as int,i)+r.flags[i])
        ==high(r.value as int,i)+signed(r.sub,radix(64-i)*r.flags[64]),
    decreases 64-i,
{
    if i==64 {
        bound(r.left,i);
        bound(r.right,i);
        bound(r.value,i);
        assert(radix(0)==1);
    } else {
        telescope(r,i+1);
        assert(equation(r,i));
        assert(radix(64-i)==2*radix(64-(i+1)));
        assert(radix(64-i)*r.flags[64]==2*(radix(64-(i+1))*r.flags[64])) by(nonlinear_arith)
            requires radix(64-i)==2*radix(64-(i+1));
    }
}

pub open spec fn result(r:Word)->bool {
    let m=18446744073709551616int;
    let exact=r.left+signed(r.sub,r.right as int);
    &&& exact==r.value+signed(r.sub,m*r.flags[64])
    &&& r.value==exact%m
    &&& (r.flags[64]==1)==if r.sub {r.left<r.right} else {r.left+r.right>=m}
}

pub proof fn word_result(t:Expected,d:Seq<Definition>,k:int,a:Seq<App>,h:usize,e:usize,r:Word)
    requires complete_library(t,d),tables(d),conclusion_at(t,d,k,a,h,e),wired(a,e,r),
    ensures result(r),
{
    assert forall |i:int| 0<=i<64 implies #[trigger] equation(r,i) by {
        let j=a[e as int].args@[i] as int;
        assert(cell(a,j,r,i));
        cell_iff(d,a,j,r,i);
    }
    telescope(r,0);
    radix64();
    assert(r.flags[64]==0 || r.flags[64]==1);
}

// Construct flags without assuming a proof or any output bit.
pub open spec fn flag(x:u64,y:u64,sub:bool,i:int)->int
    decreases i,
{
    if i<=0 {0} else {
        flag_wire(4*digit(x as int,i-1)+2*digit(y as int,i-1)+flag(x,y,sub,i-1),sub)
    }
}

pub open spec fn canonical(x:u64,y:u64,sub:bool)->Word {
    let exact=x+signed(sub,y as int);
    Word {
        left:x,right:y,sub:sub,
        value:(exact%18446744073709551616int) as u64,
        flags:Seq::new(65,|i:int|flag(x,y,sub,i)),
    }
}

proof fn canonical_links(x:u64,y:u64,sub:bool)
    ensures links(canonical(x,y,sub)),
{
    let r=canonical(x,y,sub);
    assert forall |i:int| 0<=i<=64 implies 0<= #[trigger] r.flags[i] <2 by {
        assert(r.flags[i]==flag(x,y,sub,i));
    }
}

// At column i, the unconsumed suffixes differ by the top overflow times
// 2^(64-i). Dividing by two determines the next carry and the next suffix.
proof fn suffix_value(x:u64,y:u64,sub:bool,i:int)
    requires 0<=i<=64,
    ensures ({
        let r=canonical(x,y,sub);
        let top=(x+signed(sub,y as int))/18446744073709551616int;
        high(x as int,i)+signed(sub,high(y as int,i)+r.flags[i])
            ==high(r.value as int,i)+radix(64-i)*top
    }),
    decreases i,
{
    let r=canonical(x,y,sub);
    let top=(x+signed(sub,y as int))/18446744073709551616int;
    canonical_links(x,y,sub);
    if i==0 {
        radix64();
        let total=x+signed(sub,y as int);
        assert(0<=total%18446744073709551616int<=u64::MAX);
        assert(total==total%18446744073709551616int+18446744073709551616int*top);
        assert(radix(64)*top==18446744073709551616int*top);
        assert(r.flags[0]==0);
    } else {
        suffix_value(x,y,sub,i-1);
        let j=i-1;
        let k=inputs(r,j);
        column_identity(digit(x as int,j),digit(y as int,j),r.flags[j],sub);
        assert(r.flags[i]==flag_wire(k,sub));
        assert(radix(64-j)==2*radix(64-i));
        assert(radix(64-j)*top==2*(radix(64-i)*top)) by(nonlinear_arith)
            requires radix(64-j)==2*radix(64-i);
        assert(sum_wire(k)==digit(r.value as int,j));
        assert(high(x as int,j)==2*high(x as int,i)+digit(x as int,j));
        assert(high(y as int,j)==2*high(y as int,i)+digit(y as int,j));
        assert(high(r.value as int,j)==2*high(r.value as int,i)+digit(r.value as int,j));
        assert(high(x as int,i)+signed(sub,high(y as int,i)+r.flags[i])
            ==high(r.value as int,i)+radix(64-i)*top);
    }
}

pub open spec fn encoded(r:Word,i:int)->bool {
    let k=inputs(r,i);
    &&& 0<=k<8
    &&& digit(r.value as int,i)==sum_wire(k)
    &&& r.flags[i+1]==flag_wire(k,r.sub)
}

pub proof fn all_inputs(x:u64,y:u64,sub:bool)
    ensures ({
        let r=canonical(x,y,sub);
        &&& links(r) && result(r)
        &&& forall |i:int| 0<=i<64 ==> #[trigger] encoded(r,i)
    }),
{
    let r=canonical(x,y,sub);
    canonical_links(x,y,sub);
    let top=(x+signed(sub,y as int))/18446744073709551616int;
    assert forall |i:int| 0<=i<64 implies #[trigger] encoded(r,i) by {
        suffix_value(x,y,sub,i);
        suffix_value(x,y,sub,i+1);
        let k=inputs(r,i);
        column_identity(digit(x as int,i),digit(y as int,i),r.flags[i],sub);
        assert(r.flags[i+1]==flag_wire(k,sub));
        assert(radix(64-i)==2*radix(64-(i+1)));
        assert(radix(64-i)*top==2*(radix(64-(i+1))*top)) by(nonlinear_arith)
            requires radix(64-i)==2*radix(64-(i+1));
    }
    assert forall |i:int| 0<=i<64 implies #[trigger] equation(r,i) by {
        assert(encoded(r,i));
        column_identity(digit(x as int,i),digit(y as int,i),r.flags[i],sub);
    }
    telescope(r,0);
    radix64();
    assert(r.flags[64]==0 || r.flags[64]==1);
}

proof fn flag_unique(r:Word,i:int)
    requires links(r),0<=i<=64,forall |w:int| 0<=w<64 ==> #[trigger] encoded(r,w),
    ensures r.flags[i]==flag(r.left,r.right,r.sub,i),
    decreases i,
{
    if i>0 {
        flag_unique(r,i-1);
        assert(encoded(r,i-1));
    }
}

pub proof fn unique_word(t:Expected,d:Seq<Definition>,k:int,a:Seq<App>,h:usize,e:usize,r:Word)
    requires complete_library(t,d),tables(d),conclusion_at(t,d,k,a,h,e),wired(a,e,r),
    ensures result(r),r==canonical(r.left,r.right,r.sub),
        r.sub && r.left==0 ==> r.value==(-(r.right as int))%18446744073709551616int,
{
    word_result(t,d,k,a,h,e,r);
    assert forall |i:int| 0<=i<64 implies #[trigger] encoded(r,i) by {
        let j=a[e as int].args@[i] as int;
        assert(cell(a,j,r,i));
        cell_iff(d,a,j,r,i);
    }
    let s=canonical(r.left,r.right,r.sub);
    assert forall |i:int| 0<=i<65 implies #[trigger] r.flags[i]==s.flags[i] by {
        flag_unique(r,i);
    }
    assert(ext_equal(r.flags,s.flags));
}

// This converse concerns definition expansion. It does not manufacture a
// proof stream or assert that a particular compiler terminates.
pub proof fn correct_columns_expand(d:Seq<Definition>,a:Seq<App>,e:usize,r:Word)
    requires tables(d),wired(a,e,r),r==canonical(r.left,r.right,r.sub),
    ensures forall |i:int| 0<=i<64 ==> ({
        let j=#[trigger] a[e as int].args@[i] as int;
        expand(d,a,0,j)==Some(0usize)
    }),
{
    all_inputs(r.left,r.right,r.sub);
    assert forall |i:int| 0<=i<64 implies ({
        let j=#[trigger] a[e as int].args@[i] as int;
        expand(d,a,0,j)==Some(0usize)
    }) by {
        let j=a[e as int].args@[i] as int;
        assert(cell(a,j,r,i));
        assert(encoded(r,i));
        cell_iff(d,a,j,r,i);
    }
}

// The public board text uses the internal parenthesized spelling from
// Expected.rows. The source judgment checks the outer dollar delimiters.
pub open spec fn args_text(t:Expected,r:Word,i:int,k:int,b:Seq<u8>)->Seq<u8>
    decreases 4-k,
{
    if k>=4 {seq![41u8,32u8]+b}
    else {
        let id=if k==outputs(r,i){0int}else{1int};
        t.names@[id].0@+seq![32u8]+args_text(t,r,i,k+1,b)
    }
}

pub open spec fn cells_text(t:Expected,r:Word,i:int)->Seq<u8>
    decreases 64-i,
{
    if i>=64 {seq![41u8]}
    else {
        let id=pair_id(inputs(r,i),r.sub);
        seq![40u8,32u8]+t.names@[id].0@+seq![32u8]
            +args_text(t,r,i,0,cells_text(t,r,i+1))
    }
}

pub open spec fn board_text(t:Expected,r:Word)->Seq<u8> {
    seq![40u8,32u8]+t.names@[2].0@+seq![32u8]+cells_text(t,r,0)
}

proof fn read_args(t:Expected,r:Word,i:int,a:Seq<App>,args:Seq<usize>,rest:Seq<usize>,
    k:int,b:Seq<u8>,j:int)
    requires crate::text::clean_names(t.names@),0<=k<=4,args.len()+k==4,
        j<a.len(),a.len()<=usize::MAX,rest.len()>0,
        forall |p:int| 0<=p<args.len() ==> #[trigger] args[p]<j,
        crate::text::spells(a,t.names@,0,args_text(t,r,i,k,b),args+seq![VAR]+rest),
    ensures crate::text::spells(a,t.names@,0,b,rest),
        forall |p:int| 0<=p<args.len() ==> leaf(a,#[trigger] args[p] as int,
            if p+k==outputs(r,i){0int}else{1int}),
    decreases 4-k,
{
    let n=t.names@;
    if k==4 {
        assert(ext_equal(args+seq![VAR]+rest,seq![VAR]+rest));
        crate::text::read_close(a,n,0,rest,b);
    } else {
        crate::conversion::formal_marker();
        let id=if k==outputs(r,i){0int}else{1int};
        let tail=args.skip(1)+seq![VAR]+rest;
        assert(ext_equal(seq![args[0]]+tail,args+seq![VAR]+rest));
        crate::text::read_leaf(a,n,args[0],tail,id,args_text(t,r,i,k+1,b));
        assert forall |p:int| 0<=p<args.skip(1).len() implies #[trigger] args.skip(1)[p]<j by {
            assert(args.skip(1)[p]==args[p+1]);
        }
        read_args(t,r,i,a,args.skip(1),rest,k+1,b,j);
        assert forall |p:int| 0<=p<args.len() implies leaf(a,#[trigger] args[p] as int,
            if p+k==outputs(r,i){0int}else{1int}) by {
            if p>0 {assert(args.skip(1)[p-1]==args[p]);}
        }
    }
}

proof fn read_cells(t:Expected,r:Word,i:int,a:Seq<App>,xs:Seq<usize>)
    requires crate::text::clean_names(t.names@),t.names@.len()>=129,
        crate::machine::formed(a,t.names@.len() as int,0),a.len()<=usize::MAX,
        links(r),0<=i<=64,xs.len()+i==64,
        forall |p:int| 0<=p<xs.len() ==> #[trigger] xs[p]<a.len(),
        crate::text::spells(a,t.names@,0,cells_text(t,r,i),xs+seq![VAR]),
    ensures forall |p:int| 0<=p<xs.len() ==> #[trigger] cell(a,xs[p] as int,r,p+i),
    decreases 64-i,
{
    if i<64 {
        crate::conversion::formal_marker();
        let j=xs[0];
        let rest=xs.skip(1)+seq![VAR];
        let b=cells_text(t,r,i+1);
        let id=pair_id(inputs(r,i),r.sub);
        assert(ext_equal(seq![j]+rest,xs+seq![VAR]));
        assert(113<=id<129);
        crate::text::read_application(a,t.names@,0,j,rest,id,args_text(t,r,i,0,b));
        let args=a[j as int].args@;
        assert(args.len()==4);
        read_args(t,r,i,a,args,rest,0,b,j as int);
        assert(cell(a,j as int,r,i));
        assert forall |p:int| 0<=p<xs.skip(1).len() implies #[trigger] xs.skip(1)[p]<a.len() by {
            assert(xs.skip(1)[p]==xs[p+1]);
        }
        read_cells(t,r,i+1,a,xs.skip(1));
        assert forall |p:int| 0<=p<xs.len() implies #[trigger] cell(a,xs[p] as int,r,p+i) by {
            if p>0 {
                assert(xs.skip(1)[p-1]==xs[p]);
                assert(cell(a,xs.skip(1)[p-1] as int,r,p-1+(i+1)));
            }
        }
    }
}

pub proof fn from_text(t:Expected,mmb:Seq<u8>,k:int,r:Word)
    requires crate::file::accepted(mmb,t),crate::file::expanded(t),table_sources(t),
        links(r),0<=k<t.rows@.len(),t.rows@[k].0@==board_text(t,r),
    ensures result(r),r==canonical(r.left,r.right,r.sub),
{
    crate::file::accepted_source(mmb,t);
    crate::file::inspect_expansion(t);
    let d=choose |d:Seq<Definition>| #[trigger] complete_library(t,d);
    tables_from_text(t,d);
    crate::text::names_clean(t);
    crate::conversion::formal_marker();
    assert(crate::file::conclusion(t,d,k));
    let (a,h,e)=choose |a:Seq<App>,h:usize,e:usize| #[trigger] conclusion_at(t,d,k,a,h,e);
    let xs=a[e as int].args@;
    assert(ext_equal(seq![e]+seq![],seq![e]));
    crate::text::read_application(a,t.names@,0,e,seq![],2,cells_text(t,r,0));
    assert(ext_equal(xs+seq![VAR]+seq![],xs+seq![VAR]));
    read_cells(t,r,0,a,xs);
    assert forall |i:int| 0<=i<64 implies #[trigger] cell(a,xs[i] as int,r,i) by {
        assert(cell(a,xs[i] as int,r,i+0));
    }
    assert(wired(a,e,r));
    unique_word(t,d,k,a,h,e,r);
}

// Byte templates for the bodies of the fixed arithmetic declarations.
// The positions below are the inspected names in the checked specification.
pub open spec fn call_text(t:Expected,id:int,body:Seq<u8>)->Seq<u8> {
    seq![40u8,32u8]+t.names@[id].0@+seq![32u8]+body
}

pub open spec fn two_formals(v:usize,x:int,b:Seq<u8>)->Seq<u8> {
    crate::text::formal_text(v,x)+seq![32u8]+(crate::text::formal_text(v,x+1)+seq![32u8]+b)
}

pub open spec fn table_text(t:Expected,v:int)->Seq<u8> {
    call_text(t,3+v,two_formals(2,0,seq![41u8]))
}

pub open spec fn combined_text(t:Expected,s:int,f:int)->Seq<u8> {
    let right=call_text(t,f,two_formals(4,2,seq![41u8,32u8]+seq![41u8]));
    let left=call_text(t,f,two_formals(4,0,seq![41u8,32u8]+right));
    call_text(t,s,left)
}

pub open spec fn table_sources(t:Expected)->bool {
    &&& t.names@.len()>=129 && t.bodies@.len()>=126
    &&& t.bodies@[0].0@==seq![102u8] && t.bodies@[1].0@==seq![116u8]
    &&& forall |k:int| 0<=k<8 ==> ({
        &&& (#[trigger] t.bodies@[86+k]).0@==table_text(t,sum_wire(k))
        &&& t.bodies@[94+k].0@==table_text(t,flag_wire(k,true))
        &&& t.bodies@[102+k].0@==table_text(t,flag_wire(k,false))
        &&& t.bodies@[110+k].0@==combined_text(t,89+k,105+k)
        &&& t.bodies@[118+k].0@==combined_text(t,89+k,97+k)
    })
}

proof fn read_pair(t:Expected,d:Seq<Definition>,id:int,j:usize,rest:Seq<usize>,
    op:int,x:int,tail:Seq<u8>)
    requires crate::text::clean_names(t.names@),(5<=id<17 || 89<=id<129),id<t.names@.len(),id<d.len()+3,
        crate::file::definition_at(t,d,id-3),3<=op<id,crate::machine::arity(op as usize)==2,
        j<d[id-3].arena.len(),0<=x && x+1<d[id-3].vars,tail.len()>0,
        crate::text::spells(d[id-3].arena,t.names@,d[id-3].vars,
            call_text(t,op,two_formals(d[id-3].vars,x,tail)),seq![j]+rest),
    ensures binary(d[id-3].arena,j as int,op,x,x+1),
        crate::text::spells(d[id-3].arena,t.names@,d[id-3].vars,tail,seq![VAR]+rest),
{
    crate::conversion::formal_marker();
    let a=d[id-3].arena;
    let v=d[id-3].vars;
    let n=t.names@;
    let args=a[j as int].args@;
    crate::text::read_application(a,n,v,j,rest,op,two_formals(v,x,tail));
    assert(v==2 || v==4);
    assert(j>=v && args.len()==2);
    let next=seq![VAR]+rest;
    let more=seq![args[1]]+next;
    let y=crate::text::formal_text(v,x+1)+seq![32u8]+tail;
    assert(ext_equal(seq![args[0]]+more,args+seq![VAR]+rest));
    assert(ext_equal(two_formals(v,x,tail),crate::text::formal_text(v,x)+(seq![32u8]+y)));
    crate::text::read_formal(a,n,v,id,args[0],more,x,y);
    assert(ext_equal(y,crate::text::formal_text(v,x+1)+(seq![32u8]+tail)));
    crate::text::read_formal(a,n,v,id,args[1],next,x+1,tail);
}

proof fn read_table(t:Expected,d:Seq<Definition>,id:int,v:int)
    requires crate::text::clean_names(t.names@),(5<=id<17 || 89<=id<113),id<t.names@.len(),id<d.len()+3,
        crate::file::definition_at(t,d,id-3),0<=v<2,t.bodies@[id-3].0@==table_text(t,v),
    ensures bit_table(d[id-3],v),
{
    let b=d[id-3];
    assert(ext_equal(seq![b.root]+seq![],seq![b.root]));
    read_pair(t,d,id,b.root,seq![],3+v,0,seq![41u8]);
    assert(leaf(b.arena,0,VAR as int));
    assert(leaf(b.arena,1,VAR as int));
}

// same and noPair reverse the two arguments of xor and meet.
proof fn read_reversed(t:Expected,d:Seq<Definition>,id:int)
    requires crate::text::clean_names(t.names@),17<=id<25,
        t.names@.len()>=129,d.len()>=126,
        crate::file::definition_at(t,d,id-3),crate::reference::reverse_row(t,id),
    ensures binary(d[id-3].arena,d[id-3].root as int,crate::reference::reverse_id(id),1,0),
{
    crate::conversion::formal_marker();
    let b=d[id-3];
    let a=b.arena;
    let args=a[b.root as int].args@;
    let op=crate::reference::reverse_id(id);
    let end=seq![VAR];
    assert(ext_equal(seq![b.root]+seq![],seq![b.root]));
    crate::text::read_application(a,t.names@,2,b.root,seq![],op,seq![116u8,32u8,102u8,32u8,41u8]);
    assert(args.len()==2);
    let more=seq![args[1]]+end;
    assert(ext_equal(seq![args[0]]+more,args+seq![VAR]+seq![]));
    assert(ext_equal(seq![116u8,32u8,102u8,32u8,41u8],crate::text::formal_text(2,1)+(seq![32u8]+seq![102u8,32u8,41u8])));
    crate::text::read_formal(a,t.names@,2,id,args[0],more,1,seq![102u8,32u8,41u8]);
    assert(ext_equal(seq![102u8,32u8,41u8],crate::text::formal_text(2,0)+(seq![32u8]+seq![41u8])));
    crate::text::read_formal(a,t.names@,2,id,args[1],end,0,seq![41u8]);
}

proof fn reversed_head(d:Seq<Definition>,id:int,op:int,v:int)
    requires 17<=id<25,d.len()>=126,5<=op<id,0<=v<2,
        d[op-3].vars==2,head(d,op)==Some(v as usize),d[id-3].vars==2,
        leaf(d[id-3].arena,0,VAR as int),leaf(d[id-3].arena,1,VAR as int),
        binary(d[id-3].arena,d[id-3].root as int,op,1,0),
    ensures head(d,id)==Some((1-v) as usize),
{
    let b=d[id-3];
    let p=d.take(id-3);
    crate::conversion::formal_marker();
    assert(ext_equal(p.take(op-3),d.take(op-3)));
    assert(b.arena[b.root as int].args@[v]==1-v);
    assert(expand(p,b.arena,2,1-v)==Some((1-v) as usize));
    assert(expand(p,b.arena,2,b.root as int)==Some((1-v) as usize));
}

// The slot is zero-based. For a combined column its low bit is the
// outgoing flag and its high bit is the sum or difference bit.
pub open spec fn expected_slot(id:int)->int {
    if id<5 {id-3}
    else if id<17 {crate::reference::logic_wire(id)}
    else if id<21 {((id-17)/2==(id-17)%2) as int}
    else if id<25 {(id!=24) as int}
    else if id<89 {crate::reference::transpose_index(id-25)}
    else if id<97 {sum_wire(id-89)}
    else if id<113 {flag_wire((id-97)%8,id<105)}
    else {2*sum_wire((id-113)%8)+flag_wire((id-113)%8,id>=121)}
}

proof fn routing_head(t:Expected,d:Seq<Definition>,id:int)
    requires 17<=id<89,crate::text::source(t),crate::text::canonical_text(t),
        crate::reference::established(crate::GENESIS@),complete_library(t,d),tables(d),
    ensures head(d,id)==Some(expected_slot(id) as usize),
{
    crate::conversion::formal_marker();
    crate::reference::selected_routing(t);
    crate::text::names_clean(t);
    assert(crate::file::definition_at(t,d,id-3));
    let b=d[id-3];
    if id<25 {
        let op=crate::reference::reverse_id(id);
        let v=crate::reference::logic_wire(op);
        crate::reference::selected_logic(t,op);
        assert(crate::file::definition_at(t,d,op-3));
        read_table(t,d,op,v);
        bit_head(d,op,v);
        assert(crate::reference::reverse_row(t,id));
        read_reversed(t,d,id);
        reversed_head(d,id,op,v);
        assert(1-v==expected_slot(id));
    } else {
        let j=id-25;
        let slot=crate::reference::transpose_index(j);
        assert(crate::reference::transpose_row(t,j));
        crate::text::read_projection(b.arena,t.names@,b.root,slot as usize,id);
        assert(expand(d.take(id-3),b.arena,64,b.root as int)==Some(slot as usize));
    }
}

pub open spec fn fixed_library(t:Expected,d:Seq<Definition>)->bool {
    &&& complete_library(t,d) && d.len()>=126
    &&& forall |id:int| 3<=id<129 ==> #[trigger] head(d,id)==Some(expected_slot(id) as usize)
        && 0<=expected_slot(id)<d[id-3].vars
}

// This checks the actual expanded definitions of a single library,
// including those not invoked by a particular theorem.
pub proof fn fixed_definitions(t:Expected,m:Seq<u8>,d:Seq<Definition>)
    requires crate::reference::established(crate::GENESIS@),
        crate::file::accepted(m,t),complete_library(t,d),
    ensures fixed_library(t,d),
{
    crate::file::accepted_source(m,t);
    reveal(crate::file::expanded);
    assert(crate::file::expanded(t));
    crate::text::checked_layout(t);
    let u=choose |u:Expected| crate::text::canonical_text(u) && #[trigger] table_sources(u)
        && crate::reference::spelling(u);
    same_tables(t,u);
    tables_from_text(t,d);
    assert forall |id:int| 3<=id<129 implies
        #[trigger] head(d,id)==Some(expected_slot(id) as usize)
        && 0<=expected_slot(id)<d[id-3].vars by {
        fixed_slot(t,d,id);
    }
}

proof fn fixed_slot(t:Expected,d:Seq<Definition>,id:int)
    requires crate::reference::established(crate::GENESIS@),
        crate::text::source(t),crate::text::canonical_text(t),complete_library(t,d),
        tables(d),3<=id<129,
    ensures head(d,id)==Some(expected_slot(id) as usize),0<=expected_slot(id)<d[id-3].vars,
{
    crate::text::names_clean(t);
    crate::conversion::formal_marker();
    assert(crate::file::definition_at(t,d,id-3));
    let b=d[id-3];
    let v=expected_slot(id);
    if id<5 {
        assert(selector(b,id-3));
        assert(expand(d.take(id-3),b.arena,2,id-3)==Some(v as usize));
    } else if id<17 {
        crate::reference::selected_logic(t,id);
        read_table(t,d,id,v);
        bit_head(d,id,v);
    } else if id<89 {
        routing_head(t,d,id);
    } else if id<113 {
        let k=(id-89)%8;
        assert(column_defs(d,k,id<105));
        assert(bit_table(b,v));
        bit_head(d,id,v);
    } else {
        table_entry(d,(id-113)%8,id>=121);
    }
}

// The three bitwise families are already in the fixed prefix. Their two
// input bits select one definition, whose actual body selects argument 0 or 1.
pub open spec fn logic_id(base:int,x:u64,y:u64,i:usize)->int {
    base+2*(((x>>i)&1) as int)+(((y>>i)&1) as int)
}

pub open spec fn logic_value(base:int,x:u64,y:u64)->u64 {
    if base==5 { x & y } else if base==9 { x | y } else { x ^ y }
}

proof fn bit_choice(base:int,x:u64,y:u64,i:usize)
    requires base==5 || base==9 || base==13,i<64,
    ensures 5<=logic_id(base,x,y,i)<17,
        crate::reference::logic_wire(logic_id(base,x,y,i))
            ==((logic_value(base,x,y)>>i)&1) as int,
{
    let a=(x>>i)&1;
    let b=(y>>i)&1;
    assert(a<=1 && b<=1) by(bit_vector)
        requires a==(x>>i)&1,b==(y>>i)&1,i<64;
    if base==5 {
        assert((((x & y)>>i)&1)==1 <==> (a==1 && b==1)) by(bit_vector)
            requires a==(x>>i)&1,b==(y>>i)&1,i<64;
    } else if base==9 {
        assert((((x | y)>>i)&1)==1 <==> (a==1 || b==1)) by(bit_vector)
            requires a==(x>>i)&1,b==(y>>i)&1,i<64;
    } else {
        assert((((x ^ y)>>i)&1)==1 <==> (a!=b)) by(bit_vector)
            requires a==(x>>i)&1,b==(y>>i)&1,i<64;
    }
    let v=logic_value(base,x,y);
    assert(((v>>i)&1)<=1) by(bit_vector);
}

pub proof fn logic_entry(t:Expected,mmb:Seq<u8>,d:Seq<Definition>,base:int,x:u64,y:u64,i:usize)
    requires crate::reference::established(crate::GENESIS@),crate::text::canonical_text(t),
        crate::file::accepted(mmb,t),complete_library(t,d),base==5 || base==9 || base==13,i<64,
    ensures ({
        let id=logic_id(base,x,y,i);
        &&& 5<=id<17
        &&& t.names@[id].0@==crate::reference::logic_name(id)
        &&& head(d,id)==Some((((logic_value(base,x,y)>>i)&1) as usize))
    }),
{
    crate::file::accepted_source(mmb,t);
    bit_choice(base,x,y,i);
    let id=logic_id(base,x,y,i);
    let v=crate::reference::logic_wire(id);
    crate::reference::selected_logic(t,id);
    let u=choose |u:Expected| crate::text::canonical_text(u) && #[trigger] table_sources(u)
        && crate::reference::spelling(u);
    same_tables(t,u);
    tables_from_text(t,d);
    crate::text::names_clean(t);
    assert(crate::file::definition_at(t,d,id-3));
    read_table(t,d,id,v);
    bit_head(d,id,v);
}


pub open spec fn placed(c:App,id:usize,slot:usize,h:usize,e:usize,j:int)->bool {
    &&& h==0 && e==j+2 && c.id==id
    &&& c.args@.len()==crate::machine::arity(c.id)
    &&& forall |k:int| 0<=k<c.args@.len() ==> (#[trigger] c.args@[k])==
        if k==slot {0usize} else {1usize}
}

// A closed expression needs only the two literals, one application per
// column and two board roots. The reference supplies definitions, never
// a row, an answer, or a proof for the requested operands.
pub open spec fn instance(d:Seq<Definition>,ids:Seq<usize>,a:Seq<App>)->bool {
    &&& ids.len()==64 && a.len()==68
    &&& crate::machine::formed(a,129,0)
    &&& leaf(a,0,0) && leaf(a,1,1)
    &&& a[66].id==2 && a[67].id==2
    &&& a[66].args@.len()==64 && a[67].args@.len()==64
    &&& forall |i:int| 0<=i<64 ==> ({
        let c=#[trigger] a[i+2];
        &&& a[66].args@[i]==0 && a[67].args@[i]==i+2
        &&& c.id==ids[i]
        &&& forall |j:int| 0<=j<c.args@.len() ==> (#[trigger] c.args@[j])==
            if head(d,c.id as int)==Some(j as usize) {0usize} else {1usize}
        &&& expand(d,a,0,i+2)==Some(0usize)
    })
}

// This constructor is checked only in the proof build. Its argument lists
// are concrete Vecs, just like the terms read by the MM0 machine.
fn make_board(ids:&alloc::vec::Vec<usize>,slots:&alloc::vec::Vec<usize>,
    Ghost(t):Ghost<Expected>,Ghost(d):Ghost<Seq<Definition>>)->(a:alloc::vec::Vec<App>)
    requires fixed_library(t,d),ids.len()==64,slots.len()==64,
        forall |i:int| 0<=i<64 ==> ({
            let id=#[trigger] ids@[i] as int;
            &&& id==0 || (3<=id<129 && (id<25 || id>=89))
            &&& id!=0 ==> head(d,id)==Some(slots@[i])
        }),
    ensures instance(d,ids@,a@),
{
    use alloc::vec::Vec;
    let mut a=Vec::<App>::new();
    a.push(App{id:0,args:Vec::new()});
    a.push(App{id:1,args:Vec::new()});
    let mut hyp=Vec::<usize>::new();
    let mut end=Vec::<usize>::new();
    let mut i=0usize;
    while i<64
        invariant i<=64,ids.len()==64,slots.len()==64,fixed_library(t,d),
            a.len()==i+2,hyp.len()==i,end.len()==i,
            leaf(a@,0,0),leaf(a@,1,1),
            forall |j:int| 0<=j<64 ==> ({
                let id=#[trigger] ids@[j] as int;
                &&& id==0 || (3<=id<129 && (id<25 || id>=89))
                &&& id!=0 ==> head(d,id)==Some(slots@[j])
            }),
            forall |j:int| 0<=j<i ==>
                #[trigger] placed(a@[j+2],ids@[j],slots@[j],hyp@[j],end@[j],j),
        decreases 64-i,
    {
        let id=ids[i];
        let slot=slots[i];
        let n=if id==0 {0usize} else if id>=113 {4usize} else {2usize};
        let mut args=Vec::<usize>::new();
        while args.len()<n
            invariant args.len()<=n<=4,
                forall |k:int| 0<=k<args.len() ==> (#[trigger] args@[k])==
                    if k==slot {0usize} else {1usize},
            decreases n-args.len(),
        {
            let b=if args.len()==slot {0usize} else {1usize};
            args.push(b);
        }
        assert(n==crate::machine::arity(id));
        let ghost prev=a@;
        let ghost h=hyp@;
        let ghost e=end@;
        a.push(App{id,args});
        hyp.push(0);
        end.push(i+2);
        proof {
            assert forall |j:int| 0<=j<i+1 implies
                #[trigger] placed(a@[j+2],ids@[j],slots@[j],hyp@[j],end@[j],j) by {
                if j<i {
                    assert(placed(prev[j+2],ids@[j],slots@[j],h[j],e[j],j));
                } else {
                    assert(a@[j+2].args@==args@);
                }
            }
        }
        i+=1;
    }
    let ghost prev=a@;
    a.push(App{id:2,args:hyp});
    a.push(App{id:2,args:end});
    proof {
        assert forall |j:int| 0<=j<64 implies
            #[trigger] placed(a@[j+2],ids@[j],slots@[j],a@[66].args@[j],a@[67].args@[j],j) by {
            assert(placed(prev[j+2],ids@[j],slots@[j],hyp@[j],end@[j],j));
        }
        finish_board(t,d,ids@,slots@,a@);
    }
    a
}

proof fn finish_board(t:Expected,d:Seq<Definition>,ids:Seq<usize>,slots:Seq<usize>,a:Seq<App>)
    requires fixed_library(t,d),ids.len()==64,slots.len()==64,a.len()==68,
        leaf(a,0,0),leaf(a,1,1),a[66].id==2,a[67].id==2,
        a[66].args@.len()==64,a[67].args@.len()==64,
        forall |i:int| 0<=i<64 ==> ({
            let id=#[trigger] ids[i] as int;
            &&& id==0 || (3<=id<129 && (id<25 || id>=89))
            &&& id!=0 ==> head(d,id)==Some(slots[i])
        }),
        forall |j:int| 0<=j<64 ==>
            #[trigger] placed(a[j+2],ids[j],slots[j],a[66].args@[j],a[67].args@[j],j),
    ensures instance(d,ids,a),
{
    crate::conversion::formal_marker();
    assert forall |i:int| 0<=i<a.len() implies ({
        let c=#[trigger] a[i];
        &&& c.id<129 && c.args@.len()==crate::machine::arity(c.id)
        &&& forall |k:int| 0<=k<c.args@.len() ==> ({
            let j=#[trigger] c.args@[k];
            j<i && a[j as int].id!=2
        })
    }) by {
        let c=a[i];
        if 2<=i<66 {
            let b=i-2;
            assert(placed(a[b+2],ids[b],slots[b],a[66].args@[b],a[67].args@[b],b));
            assert(c.id==ids[b]);
        }
        assert forall |k:int| 0<=k<c.args@.len() implies ({
            let j=#[trigger] c.args@[k];
            j<i && a[j as int].id!=2
        }) by {
            let j=c.args@[k];
            if i>=66 {
                assert(placed(a[k+2],ids[k],slots[k],a[66].args@[k],a[67].args@[k],k));
                assert(a[k+2].id==ids[k]);
                assert(j==0 || j==k+2);
            } else {
                assert(j<=1);
            }
        }
    }
    assert(crate::machine::formed(a,129,0));
    assert forall |i:int| 0<=i<64 implies ({
        let c=#[trigger] a[i+2];
        &&& a[66].args@[i]==0 && a[67].args@[i]==i+2
        &&& c.id==ids[i]
        &&& forall |j:int| 0<=j<c.args@.len() ==> (#[trigger] c.args@[j])==
            if head(d,c.id as int)==Some(j as usize) {0usize} else {1usize}
        &&& expand(d,a,0,i+2)==Some(0usize)
    }) by {
        let c=a[i+2];
        let id=c.id as int;
        assert(placed(a[i+2],ids[i],slots[i],a[66].args@[i],a[67].args@[i],i));
        assert(id==ids[i]);
        if id!=0 {
            assert(head(d,id)==Some(slots[i]));
            assert(crate::file::definition_at(t,d,id-3));
            assert(slots[i]<c.args@.len());
            assert(c.args@[slots[i] as int]==0);
        }
        assert(expand(d,a,0,0)==Some(0usize));
        assert(expand(d,a,0,i+2)==expand(d,a,0,0));
    }
}

// Use a reference file unrelated to the requested operands. The table
// comes from the definition scan at the start of the theorem section.
pub open spec fn projections(d:Seq<Definition>,p:Seq<usize>)->bool {
    &&& p.len()>=129
    &&& forall |j:int| 3<=j<129 ==> head(d,j)==Some(#[trigger] p[j])
}

pub proof fn reference_projections(t:Expected,m:Seq<u8>)
    requires crate::file::accepted(m,t),crate::reference::established(crate::GENESIS@),
    ensures crate::text::source(t),crate::text::canonical_text(t),
        exists |d:Seq<Definition>,p:alloc::vec::Vec<usize>|
        #[trigger] fixed_library(t,d) && #[trigger] projections(d,p@),
{
    crate::file::accepted_source(m,t);
    crate::file::sound(m,t);
    crate::text::checked_layout(t);
    let (d,p)=choose |d:Seq<Definition>,p:alloc::vec::Vec<usize>| #[trigger] complete_library(t,d)
        && #[trigger] crate::conversion::agrees(d,p@) && p@.len()==d.len()+3;
    fixed_definitions(t,m,d);
    assert forall |j:int| 3<=j<129 implies head(d,j)==Some(#[trigger] p@[j]) by {
        assert(crate::conversion::projection(d,p@,j));
    }
    assert(projections(d,p@));
}

pub open spec fn add_ids(r:Word,witness:bool)->Seq<usize> {
    Seq::new(64,|j:int| if witness {(89+inputs(r,j)) as usize}
        else {pair_id(inputs(r,j),r.sub) as usize})
}

pub open spec fn bit_ids(base:int,x:u64,y:u64)->Seq<usize> {
    Seq::new(64,|j:int| logic_id(base,x,y,j as usize) as usize)
}

fn select_board(ids:&alloc::vec::Vec<usize>,p:&alloc::vec::Vec<usize>,
    Ghost(t):Ghost<Expected>,Ghost(d):Ghost<Seq<Definition>>)->(a:alloc::vec::Vec<App>)
    requires fixed_library(t,d),projections(d,p@),ids.len()==64,
        forall |i:int| 0<=i<64 ==> (#[trigger] ids@[i]==0 || 3<=ids@[i]<25 || 89<=ids@[i]<129),
    ensures instance(d,ids@,a@),
{
    let mut slots=alloc::vec::Vec::<usize>::new();
    while slots.len()<64
        invariant slots.len()<=64,ids.len()==64,projections(d,p@),
            forall |i:int| 0<=i<64 ==> (#[trigger] ids@[i]==0 || 3<=ids@[i]<25 || 89<=ids@[i]<129),
            forall |i:int| 0<=i<slots.len() && ids@[i]!=0 ==> head(d,ids@[i] as int)==Some(#[trigger] slots@[i]),
        decreases 64-slots.len(),
    {
        let id=ids[slots.len()];
        let s=p[id];
        assert(id==0 || head(d,id as int)==Some(s));
        slots.push(s);
    }
    make_board(ids,&slots,Ghost(t),Ghost(d))
}

pub fn logic_instance(base:usize,x:u64,y:u64,p:&alloc::vec::Vec<usize>,
    Ghost(t):Ghost<Expected>,Ghost(d):Ghost<Seq<Definition>>)->(a:alloc::vec::Vec<App>)
    requires fixed_library(t,d),projections(d,p@),crate::text::source(t),base==5 || base==9 || base==13,
    ensures instance(d,bit_ids(base as int,x,y),a@),
        crate::file::derivation(t,d,logic_body(t,base as int,x,y),a@,66,67),
        forall |j:int| 0<=j<64 ==> ({
            let c=#[trigger] a@[j+2];
            let v=((logic_value(base as int,x,y)>>(j as usize))&1) as int;
            &&& c.args@.len()==2 && c.args@[0]==v && c.args@[1]==1-v
        }),
{
    let mut ids=alloc::vec::Vec::<usize>::new();
    while ids.len()<64
        invariant ids.len()<=64,base==5 || base==9 || base==13,
            forall |j:int| 0<=j<ids.len() ==> 5<= #[trigger] ids@[j]<17 &&
                ids@[j]==logic_id(base as int,x,y,j as usize),
        decreases 64-ids.len(),
    {
        let i=ids.len();
        assert(((x>>i)&1)<=1 && ((y>>i)&1)<=1) by(bit_vector);
        let u=((x>>i)&1) as usize;
        let v=((y>>i)&1) as usize;
        let id=base+2*u+v;
        assert(id==logic_id(base as int,x,y,i));
        ids.push(id);
    }
    assert(ext_equal(ids@,bit_ids(base as int,x,y)));
    let a=select_board(&ids,p,Ghost(t),Ghost(d));
    proof {
        assert forall |j:int| 0<=j<64 implies ({
            let c=#[trigger] a@[j+2];
            let v=((logic_value(base as int,x,y)>>(j as usize))&1) as int;
            &&& c.args@.len()==2 && c.args@[0]==v && c.args@[1]==1-v
        }) by {
            let c=a@[j+2];
            assert(c.id==ids@[j]);
            bit_choice(base as int,x,y,j as usize);
            assert(head(d,c.id as int)==Some(expected_slot(c.id as int) as usize));
            assert(c.args@.len()==2);
            assert(c.args@[0]<=1 && c.args@[1]<=1);
        }
        write_board(t,d,a@,ids@);
        let r=LogicWord{base:base as int,x,y,value:logic_value(base as int,x,y)};
        spell_logic(t,d,a@,r,0);
    }
    a
}

// At each column the combined definition supplies the next flag. Both
// boards therefore follow the same inputs, including on wraparound.
pub fn arithmetic_instance(x:u64,y:u64,sub:bool,p:&alloc::vec::Vec<usize>,
    Ghost(t):Ghost<Expected>,Ghost(d):Ghost<Seq<Definition>>)
    ->(pair:(alloc::vec::Vec<App>,alloc::vec::Vec<App>))
    requires fixed_library(t,d),projections(d,p@),crate::text::source(t),
    ensures ({
        let r=canonical(x,y,sub);
        &&& instance(d,add_ids(r,true),pair.0@)
        &&& instance(d,add_ids(r,false),pair.1@)
        &&& crate::file::derivation(t,d,call_text(t,2,division::bits(t,division::sum_witness(r),r.value,0)),pair.0@,66,67)
        &&& crate::file::derivation(t,d,board_text(t,r),pair.1@,66,67)
        &&& wired(pair.1@,67,r) && result(r)
        &&& forall |j:int| 0<=j<64 ==> ({
            let c=#[trigger] pair.0@[j+2];
            let v=digit(r.value as int,j);
            &&& c.args@.len()==2 && c.args@[0]==v && c.args@[1]==1-v
        })
    }),
{
    let ghost r=canonical(x,y,sub);
    proof {all_inputs(x,y,sub);}
    let mut sums=alloc::vec::Vec::<usize>::new();
    let mut ops=alloc::vec::Vec::<usize>::new();
    let mut flag=0usize;
    let mut i=0usize;
    while i<64
        invariant sums.len()==i,ops.len()==i,i<=64,flag==r.flags[i as int],flag<2,
            fixed_library(t,d),projections(d,p@),r==canonical(x,y,sub),links(r),
            forall |j:int| 0<=j<64 ==> #[trigger] encoded(r,j),
            forall |j:int| 0<=j<i ==> 89<= #[trigger] sums@[j]<97 && sums@[j]==89+inputs(r,j),
            forall |j:int| 0<=j<i ==> 113<= #[trigger] ops@[j]<129 && ops@[j]==pair_id(inputs(r,j),sub),
        decreases 64-i,
    {
        let k=4*((x>>i)%2)+2*((y>>i)%2)+flag as u64;
        proof {
            division::trial_digit(x,i as u64);
            division::trial_digit(y,i as u64);
            assert(x>>i==x>>(i as u64) && y>>i==y>>(i as u64)) by(bit_vector) requires i<64;
            assert(encoded(r,i as int));
            assert(k==inputs(r,i as int));
        }
        let id=(if sub {121usize} else {113usize})+k as usize;
        let pos=p[id];
        proof {
            assert(id==pair_id(inputs(r,i as int),sub));
            assert(head(d,id as int)==Some(pos));
            assert(head(d,id as int)==Some(expected_slot(id as int) as usize));
            assert(expected_slot(id as int)==outputs(r,i as int));
            assert(pos==outputs(r,i as int));
        }
        flag=pos%2;
        sums.push(89+k as usize);
        ops.push(id);
        i+=1;
    }
    assert(ext_equal(sums@,add_ids(r,true)));
    assert(ext_equal(ops@,add_ids(r,false)));
    let a=select_board(&sums,p,Ghost(t),Ghost(d));
    let b=select_board(&ops,p,Ghost(t),Ghost(d));
    proof {
        check_add_boards(t,d,r,a@,b@);
        write_board(t,d,a@,sums@);
        write_board(t,d,b@,ops@);
        spell_sum(t,d,a@,r,0);
        spell_arithmetic(t,d,b@,r,0);
    }
    (a,b)
}

proof fn check_add_boards(t:Expected,d:Seq<Definition>,r:Word,a:Seq<App>,b:Seq<App>)
    requires fixed_library(t,d),r==canonical(r.left,r.right,r.sub),
        instance(d,add_ids(r,true),a),instance(d,add_ids(r,false),b),
    ensures wired(b,67,r),forall |j:int| 0<=j<64 ==> ({
        let c=#[trigger] a[j+2];
        let v=digit(r.value as int,j);
        &&& c.args@.len()==2 && c.args@[0]==v && c.args@[1]==1-v
    }),
{
    all_inputs(r.left,r.right,r.sub);
    assert forall |j:int| 0<=j<64 implies ({
        let c=#[trigger] a[j+2];
        let v=digit(r.value as int,j);
        &&& c.args@.len()==2 && c.args@[0]==v && c.args@[1]==1-v
    }) by {
        let c=a[j+2];
        assert(encoded(r,j));
        assert(c.id==add_ids(r,true)[j]);
        assert(c.id==89+inputs(r,j));
        assert(head(d,c.id as int)==Some(expected_slot(c.id as int) as usize));
        assert(c.args@.len()==2);
        assert(c.args@[0]<=1 && c.args@[1]<=1);
    }
    assert forall |j:int| 0<=j<64 implies #[trigger] cell(b,b[67].args@[j] as int,r,j) by {
        let c=b[j+2];
        assert(encoded(r,j));
        assert(c.id==add_ids(r,false)[j]);
        assert(c.id==pair_id(inputs(r,j),r.sub));
        assert(head(d,c.id as int)==Some(expected_slot(c.id as int) as usize));
        assert(expected_slot(c.id as int)==outputs(r,j));
        assert(c.args@.len()==4);
        assert forall |k:int| 0<=k<4 implies ({
            let at=#[trigger] c.args@[k] as int;
            at<j+2 && leaf(b,at,if k==outputs(r,j) {0int} else {1int})
        }) by {
            assert(c.args@[k]==if k==outputs(r,j) {0usize} else {1usize});
        }
    }
}

// Serialize just the closed board. The reference supplies names and the
// fixed premise. No row for the requested arguments needs to exist yet.
spec fn literals(t:Expected,xs:Seq<usize>,k:int,b:Seq<u8>)->Seq<u8>
    decreases xs.len()-k,
{
    if k<0 || k>=xs.len() {seq![41u8,32u8]+b}
    else {t.names@[xs[k] as int].0@+seq![32u8]+literals(t,xs,k+1,b)}
}

spec fn column_bytes(t:Expected,a:Seq<App>,i:int)->Seq<u8>
    decreases 64-i,
{
    if i<0 || i>=64 {seq![41u8]} else {
        let c=a[i+2];
        let tail=column_bytes(t,a,i+1);
        if c.id==0 {t.names@[0].0@+seq![32u8]+tail}
        else {call_text(t,c.id as int,literals(t,c.args@,0,tail))}
    }
}

// Restrict this estimate to names emitted by the unextended builders.
// In particular, a 64-argument transpose definition is not a column.
spec fn inline_id(id:usize)->bool {
    id==0 || 5<=id<17 || 89<=id<105 || 113<=id<129
}

proof fn name_size(t:Expected,id:usize)
    requires crate::reference::established(crate::GENESIS@),crate::text::canonical_text(t),
        inline_id(id),id!=0,
    ensures t.names@[id as int].0@.len()<=if id>=113 {6int} else {9int},
{
    if id<17 {
        crate::reference::selected_logic(t,id as int);
    } else if id<97 {
        crate::reference::selected_sum(t,id-89);
    } else if id<105 {
        let u=choose |u:Expected| crate::text::canonical_text(u) && #[trigger] table_sources(u)
            && crate::reference::spelling(u);
        crate::text::same_genesis(t,u);
        assert(u.names@[89+(id-97)].0@==crate::reference::sum_name(id-97));
        assert(u.names@[id as int].0@==crate::reference::borrow_name(id-97));
    } else {
        crate::reference::selected_name(t,(id-113)%8,id>=121);
        assert(pair_id((id-113)%8,id>=121)==id);
    }
}

proof fn literal_size(t:Expected,xs:Seq<usize>,k:int,b:Seq<u8>)
    requires crate::text::canonical_text(t),0<=k<=xs.len(),
        forall |j:int| 0<=j<xs.len() ==> #[trigger] xs[j]<2,
    ensures literals(t,xs,k,b).len()<=b.len()+2+4*(xs.len()-k),
    decreases xs.len()-k,
{
    if k<xs.len() {
        crate::text::primitive_names(t);
        assert(xs[k]==0 || xs[k]==1);
        literal_size(t,xs,k+1,b);
    }
}

// A four-argument column costs at most 3 + 6 + 4*4 + 2 bytes.
// Charge every argument as "bad " even though one is always "ok ".
proof fn column_size(t:Expected,d:Seq<Definition>,ids:Seq<usize>,a:Seq<App>,i:int)
    requires crate::reference::established(crate::GENESIS@),crate::text::canonical_text(t),
        instance(d,ids,a),0<=i<=64,
        forall |j:int| 0<=j<64 ==> inline_id(#[trigger] ids[j]),
    ensures column_bytes(t,a,i).len()<=1+27*(64-i),
    decreases 64-i,
{
    if i<64 {
        column_size(t,d,ids,a,i+1);
        let c=a[i+2];
        assert(c.id==ids[i]);
        if c.id==0 {
            crate::text::primitive_names(t);
        } else {
            name_size(t,c.id);
            assert(c.args@.len()==crate::machine::arity(c.id));
            assert forall |k:int| 0<=k<c.args@.len() implies #[trigger] c.args@[k]<2 by {
                assert(c.args@[k]==if head(d,c.id as int)==Some(k as usize) {0usize} else {1usize});
            }
            literal_size(t,c.args@,0,column_bytes(t,a,i+1));
        }
    }
}

proof fn write_literals(t:Expected,a:Seq<App>,xs:Seq<usize>,k:int,b:Seq<u8>,rest:Seq<usize>)
    requires crate::text::clean_names(t.names@),a.len()<=usize::MAX,
        leaf(a,0,0),leaf(a,1,1),0<=k<=xs.len(),rest.len()>0,
        forall |j:int| 0<=j<xs.len() ==> #[trigger] xs[j]<2,
        crate::text::spells(a,t.names@,0,b,rest),
    ensures crate::text::spells(a,t.names@,0,literals(t,xs,k,b),xs.skip(k)+seq![VAR]+rest),
    decreases xs.len()-k,
{
    if k==xs.len() {
        crate::text::write_close(a,t.names@,rest,b);
        assert(ext_equal(xs.skip(k)+seq![VAR]+rest,seq![VAR]+rest));
    } else {
        write_literals(t,a,xs,k+1,b,rest);
        let tail=xs.skip(k+1)+seq![VAR]+rest;
        assert(ext_equal(xs.skip(k)+seq![VAR]+rest,seq![xs[k]]+tail));
        assert(xs[k]==0 || xs[k]==1);
        assert(a[xs[k] as int].id==xs[k]);
        crate::text::write_leaf(a,t.names@,xs[k],tail,literals(t,xs,k+1,b));
    }
}

proof fn write_columns(t:Expected,d:Seq<Definition>,a:Seq<App>,ids:Seq<usize>,i:int)
    requires instance(d,ids,a),crate::text::clean_names(t.names@),
        crate::machine::formed(a,t.names@.len() as int,0),0<=i<=64,
        forall |k:int| 0<=k<64 ==> (#[trigger] ids[k]==0 || 3<=ids[k]<129),
    ensures crate::text::spells(a,t.names@,0,column_bytes(t,a,i),a[67].args@.skip(i)+seq![VAR]),
    decreases 64-i,
{
    let xs=a[67].args@;
    if i==64 {
        crate::text::write_end(a,t.names@);
        assert(ext_equal(xs.skip(i)+seq![VAR],seq![VAR]));
    } else {
        write_columns(t,d,a,ids,i+1);
        let c=a[i+2];
        let more=xs.skip(i+1)+seq![VAR];
        let tail=column_bytes(t,a,i+1);
        assert(c.id==ids[i] && xs[i]==i+2);
        assert(ext_equal(xs.skip(i)+seq![VAR],seq![xs[i]]+more));
        if c.id==0 {
            crate::text::write_leaf(a,t.names@,xs[i],more,tail);
            return;
        }
        assert(c.args@.len()>0);
        assert forall |j:int| 0<=j<c.args@.len() implies #[trigger] c.args@[j]<2 by {
            assert(c.args@[j]==if head(d,c.id as int)==Some(j as usize) {0usize} else {1usize});
        }
        write_literals(t,a,c.args@,0,tail,more);
        assert(ext_equal(c.args@.skip(0),c.args@));
        crate::conversion::formal_marker();
        crate::text::write_application(a,t.names@,xs[i],more,literals(t,c.args@,0,tail));
    }
}

proof fn write_board(t:Expected,d:Seq<Definition>,a:Seq<App>,ids:Seq<usize>)
    requires instance(d,ids,a),crate::text::source(t),129<=t.names@.len(),
        forall |k:int| 0<=k<64 ==> (#[trigger] ids[k]==0 || 3<=ids[k]<129),
    ensures crate::file::derivation(t,d,call_text(t,2,column_bytes(t,a,0)),a,66,67),
{
    crate::text::names_clean(t);
    assert(crate::machine::formed(a,t.names@.len() as int,0));
    assert forall |i:int| 0<=i<64 implies ({
        let x=#[trigger] a[66].args@[i];
        x<a.len() && a[x as int].id==0 && a[x as int].args@.len()==0
    }) by {
        assert(a[i+2].id==ids[i]);
        assert(a[66].args@[i]==0);
    }
    crate::text::write_premise(t,a,66);
    write_columns(t,d,a,ids,0);
    let xs=a[67].args@;
    assert(ext_equal(xs.skip(0)+seq![VAR],xs+seq![VAR]+Seq::<usize>::empty()));
    crate::conversion::formal_marker();
    crate::text::write_application(a,t.names@,67,seq![],column_bytes(t,a,0));
    assert(ext_equal(seq![67usize]+Seq::<usize>::empty(),seq![67usize]));
    assert(expand(d,a,0,0)==Some(0usize));
    assert forall |i:int| 0<=i<64 implies ({
        let x=a[66].args@[i];
        let j=#[trigger] a[67].args@[i];
        &&& x<66 && a[x as int].id==0 && a[x as int].args@.len()==0
        &&& j<67 && expand(d,a,0,j as int)==Some(0usize)
        &&& expand(d,a,0,x as int)==expand(d,a,0,j as int)
    }) by {
        assert(a[i+2].id==ids[i]);
        assert(a[66].args@[i]==0 && a[67].args@[i]==i+2);
    }
}

pub open spec fn logic_body(t:Expected,base:int,x:u64,y:u64)->Seq<u8> {
    let r=LogicWord{base,x,y,value:logic_value(base,x,y)};
    call_text(t,2,logic_cells(t,r,0))
}

proof fn spell_binary(t:Expected,xs:Seq<usize>,p:int,b:Seq<u8>)
    requires xs.len()==2,xs[0]==p,xs[1]==1-p,
    ensures literals(t,xs,0,b)==logic_args(t,p,b),
{
    reveal_with_fuel(literals,3);
}

proof fn spell_logic(t:Expected,d:Seq<Definition>,a:Seq<App>,r:LogicWord,i:int)
    requires instance(d,bit_ids(r.base,r.x,r.y),a),0<=i<=64,
        r.base==5 || r.base==9 || r.base==13,
        forall |j:int| 0<=j<64 ==> ({
            let c=#[trigger] a[j+2];
            let v=((r.value>>(j as usize))&1) as int;
            &&& c.args@.len()==2 && c.args@[0]==v && c.args@[1]==1-v
        }),
    ensures column_bytes(t,a,i)==logic_cells(t,r,i),
    decreases 64-i,
{
    if i<64 {
        spell_logic(t,d,a,r,i+1);
        let c=a[i+2];
        let p=((r.value>>(i as usize))&1) as int;
        bit_choice(r.base,r.x,r.y,i as usize);
        assert(c.id==logic_id(r.base,r.x,r.y,i as usize));
        spell_binary(t,c.args@,p,logic_cells(t,r,i+1));
    }
}

proof fn spell_sum(t:Expected,d:Seq<Definition>,a:Seq<App>,r:Word,i:int)
    requires instance(d,add_ids(r,true),a),links(r),0<=i<=64,
        forall |j:int| 0<=j<64 ==> ({
            let c=#[trigger] a[j+2];
            let v=digit(r.value as int,j);
            &&& c.args@.len()==2 && c.args@[0]==v && c.args@[1]==1-v
        }),
    ensures column_bytes(t,a,i)==division::bits(t,division::sum_witness(r),r.value,i),
    decreases 64-i,
{
    if i<64 {
        spell_sum(t,d,a,r,i+1);
        let c=a[i+2];
        let w=division::sum_witness(r);
        assert(0<=inputs(r,i)<8);
        assert(c.id==division::bit_id(w,i));
        spell_binary(t,c.args@,digit(r.value as int,i),division::bits(t,w,r.value,i+1));
    }
}

proof fn spell_four(t:Expected,a:Seq<App>,r:Word,i:int,k:int,b:Seq<u8>)
    requires 0<=k<=4,cell(a,i+2,r,i),leaf(a,0,0),leaf(a,1,1),
        forall |j:int| 0<=j<4 ==> #[trigger] a[i+2].args@[j]<2,
    ensures literals(t,a[i+2].args@,k,b)==args_text(t,r,i,k,b),
    decreases 4-k,
{
    if k<4 {
        spell_four(t,a,r,i,k+1,b);
        let x=a[i+2].args@[k] as int;
        assert(x==0 || x==1);
        assert(leaf(a,x,if k==outputs(r,i){0int}else{1int}));
        assert(x==if k==outputs(r,i){0int}else{1int});
    }
}

proof fn spell_arithmetic(t:Expected,d:Seq<Definition>,a:Seq<App>,r:Word,i:int)
    requires instance(d,add_ids(r,false),a),wired(a,67,r),0<=i<=64,
    ensures column_bytes(t,a,i)==cells_text(t,r,i),
    decreases 64-i,
{
    if i<64 {
        spell_arithmetic(t,d,a,r,i+1);
        let c=a[i+2];
        assert(c.id==add_ids(r,false)[i] && a[67].args@[i]==i+2);
        assert(cell(a,a[67].args@[i] as int,r,i));
        assert forall |j:int| 0<=j<4 implies #[trigger] c.args@[j]<2 by {
            assert(c.args@[j]==if head(d,c.id as int)==Some(j as usize) {0usize} else {1usize});
        }
        spell_four(t,a,r,i,0,cells_text(t,r,i+1));
    }
}

// Materialize the spelling in the proof build. Neither a row supplied by
// the caller nor a numeric answer is used to obtain the literal arguments.
fn append(dst:&mut alloc::vec::Vec<u8>,src:&[u8])
    ensures final(dst)@==old(dst)@+src@,
{
    dst.extend_from_slice(src);
    assert(ext_equal(dst@,old(dst)@+src@));
}

fn append_cell(t:Expected,c:&App,out:&mut alloc::vec::Vec<u8>)
    requires c.id<t.names@.len(),t.names@.len()>=2,
        forall |j:int| 0<=j<c.args@.len() ==> #[trigger] c.args@[j]<2,
    ensures forall |b:Seq<u8>| final(out)@+b==old(out)@+
        #[trigger] call_text(t,c.id as int,literals(t,c.args@,0,b)),
{
    out.push(b'(');
    out.push(b' ');
    append(out,t.names[c.id].0);
    out.push(b' ');
    assert forall |b:Seq<u8>| out@+b==old(out)@+
        #[trigger] call_text(t,c.id as int,b) by {
        assert(ext_equal(out@+b,old(out)@+call_text(t,c.id as int,b)));
    }
    let mut j=0usize;
    while j<c.args.len()
        invariant j<=c.args.len(),t.names@.len()>=2,
            forall |k:int| 0<=k<c.args@.len() ==> #[trigger] c.args@[k]<2,
            forall |b:Seq<u8>| out@+literals(t,c.args@,j as int,b)==old(out)@+
                #[trigger] call_text(t,c.id as int,literals(t,c.args@,0,b)),
        decreases c.args.len()-j,
    {
        let ghost before=out@;
        let id=c.args[j];
        append(out,t.names[id].0);
        out.push(b' ');
        assert forall |b:Seq<u8>| out@+literals(t,c.args@,j+1,b)==old(out)@+
            #[trigger] call_text(t,c.id as int,literals(t,c.args@,0,b)) by {
            assert(ext_equal(out@+literals(t,c.args@,j+1,b),before+literals(t,c.args@,j as int,b)));
        }
        j+=1;
    }
    let ghost before=out@;
    out.push(b')');
    out.push(b' ');
    assert forall |b:Seq<u8>| out@+b==old(out)@+
        #[trigger] call_text(t,c.id as int,literals(t,c.args@,0,b)) by {
        assert(ext_equal(out@+b,before+literals(t,c.args@,j as int,b)));
    }
}

fn board_data(t:Expected,a:&alloc::vec::Vec<App>,Ghost(d):Ghost<Seq<Definition>>,
    Ghost(ids):Ghost<Seq<usize>>)->(out:alloc::vec::Vec<u8>)
    requires instance(d,ids,a@),t.names@.len()>=129,
    ensures out@==call_text(t,2,column_bytes(t,a@,0)),
        crate::text::canonical_text(t) && sized_reference(t)
            && (forall |j:int| 0<=j<64 ==> inline_id(#[trigger] ids[j])) ==> out.len()<=1737,
{
    let mut out=alloc::vec::Vec::new();
    out.push(b'(');
    out.push(b' ');
    append(&mut out,t.names[2].0);
    out.push(b' ');
    assert(ext_equal(out@+column_bytes(t,a@,0),call_text(t,2,column_bytes(t,a@,0))));
    let mut i=0usize;
    while i<64
        invariant i<=64,instance(d,ids,a@),t.names@.len()>=129,
            out@+column_bytes(t,a@,i as int)==call_text(t,2,column_bytes(t,a@,0)),
        decreases 64-i,
    {
        let c=&a[i+2];
        assert(c.id==ids[i as int]);
        assert forall |j:int| 0<=j<c.args@.len() implies #[trigger] c.args@[j]<2 by {
            assert(c.args@[j]==if head(d,c.id as int)==Some(j as usize) {0usize} else {1usize});
        }
        if c.id==0 {
            append(&mut out,t.names[0].0);
            out.push(b' ');
            assert(ext_equal(out@+column_bytes(t,a@,i+1),call_text(t,2,column_bytes(t,a@,0))));
        } else {
            append_cell(t,c,&mut out);
        }
        assert(out@+column_bytes(t,a@,i+1)==call_text(t,2,column_bytes(t,a@,0)));
        i+=1;
    }
    out.push(b')');
    assert(ext_equal(out@,call_text(t,2,column_bytes(t,a@,0))));
    proof {
        if crate::text::canonical_text(t) && sized_reference(t)
            && (forall |j:int| 0<=j<64 ==> inline_id(#[trigger] ids[j])) {
            crate::text::primitive_names(t);
            column_size(t,d,ids,a@,0);
        }
    }
    out
}

fn append_statement(out:&mut alloc::vec::Vec<u8>,label:&[u8],hyp:&[u8],body:&[u8])
    requires hyp@.len()==201,crate::text::interior(hyp@)==crate::text::literal_board(64),
        hyp@[0]==40,crate::text::board_field(body@),body@.len()>=5,
    ensures final(out)@==old(out)@+crate::text::statement(label@,crate::text::literal_board(64),
        crate::text::interior(body@)),
{
    let (_,h)=hyp.split_at(2);
    let (h,_)=h.split_at(h.len()-2);
    let (_,r)=body.split_at(2);
    let (r,_)=r.split_at(r.len()-2);
    assert(ext_equal(h@,crate::text::interior(hyp@)));
    assert(body@[0]==40);
    assert(ext_equal(r@,crate::text::interior(body@)));
    append(out,&[116u8,104u8,101u8,111u8,114u8,101u8,109u8,32u8]);
    append(out,label);
    append(out,&[58u8,32u8,36u8,32u8]);
    append(out,h);
    append(out,&[32u8,36u8,32u8,62u8,32u8,36u8,32u8]);
    append(out,r);
    append(out,&[32u8,36u8,59u8,10u8]);
    assert(ext_equal(out@,old(out)@+crate::text::statement(label@,crate::text::literal_board(64),
        crate::text::interior(body@))));
}

// A row identity takes at most 78 bytes. The longer suffix is "_witness".
// Long user-defined labels remain valid MM0 but are outside this estimate.
pub open spec fn sized_reference(t:Expected)->bool {
    &&& crate::reference::established(crate::GENESIS@)
    &&& t.labels@.len()==2
    &&& t.labels@[0].0@.len()<=86 && t.labels@[1].0@.len()<=86
}

pub open spec fn sized_pair(s:Seq<u8>)->bool {
    &&& crate::GENESIS@.len()<=s.len()<=crate::GENESIS@.len()+4078
    &&& s.take(crate::GENESIS@.len() as int)==crate::GENESIS@
}

// Only the bytes following the common prefix are appended for each row.
// Size alone does not establish label uniqueness or binary proof validity.
pub open spec fn join_rows(rows:Seq<Seq<u8>>)->Seq<u8>
    decreases rows.len(),
{
    if rows.len()==0 {crate::GENESIS@}
    else {join_rows(rows.drop_last())+rows.last().skip(crate::GENESIS@.len() as int)}
}

pub proof fn target_size(rows:Seq<Seq<u8>>)
    requires rows.len()<=4096,forall |i:int| 0<=i<rows.len() ==> sized_pair(#[trigger] rows[i]),
    ensures crate::GENESIS@.len()<=join_rows(rows).len()<=crate::GENESIS@.len()+4078*rows.len(),
        join_rows(rows).len()<=16777216,
        join_rows(rows).take(crate::GENESIS@.len() as int)==crate::GENESIS@,
    decreases rows.len(),
{
    let n=crate::GENESIS@.len() as int;
    assert(n==25993);
    assert(crate::TARGET_LIMIT==16777216);
    if rows.len()>0 {
        let p=rows.drop_last();
        assert forall |i:int| 0<=i<p.len() implies sized_pair(#[trigger] p[i]) by {
            assert(p[i]==rows[i]);
        }
        target_size(p);
        assert(sized_pair(rows[rows.len()-1]));
        assert(n<=join_rows(p).len());
        assert(ext_equal(join_rows(rows).take(n),join_rows(p).take(n)));
    } else {assert(ext_equal(join_rows(rows).take(n),crate::GENESIS@));}
}

// Start every row from the same checked definitions. The copied first
// theorem only supplies a well-formed template. The operation-specific
// constructor replaces BOTH bodies and proves their expansions separately.
pub open spec fn row_template(t:Expected,u:Expected,d:Seq<Definition>,stem:Seq<u8>)->bool {
    &&& crate::text::canonical_text(u) && crate::text::source(u)
    &&& u.names@==t.names@ && u.bodies@==t.bodies@ && u.hyp.0@==t.hyp.0@
    &&& u.bodies@.len()==126 && fixed_library(u,d) && sized_reference(u)
    &&& u.labels@[0].0@==stem+seq![95u8,119u8,105u8,116u8,110u8,101u8,115u8,115u8]
    &&& u.labels@[1].0@==stem+seq![95u8,115u8,111u8,117u8,110u8,100u8]
    &&& crate::pairing(u.labels@)==Some(None)
}

pub struct RowBytes {
    pub source:alloc::vec::Vec<u8>,
    pub witness:alloc::vec::Vec<u8>,
    pub sound:alloc::vec::Vec<u8>,
}

pub open spec fn template_bytes(t:Expected,stem:Seq<u8>,b:RowBytes)->bool {
    &&& b.witness@==stem+crate::WITNESS@ && b.sound@==stem+crate::SOUND@
    &&& b.source@==crate::text::two_statements(b.witness@,b.sound@,t.rows@[0].0@,t.rows@[0].0@)
}

pub fn row_reference(t:Expected,stem:&[u8],Ghost(d):Ghost<Seq<Definition>>)
    ->(bytes:RowBytes)
    requires crate::text::canonical_text(t),t.bodies@.len()==126,fixed_library(t,d),
    ensures template_bytes(t,stem@,bytes),
{
    proof {
        crate::text::fixed_theorems(t);
        crate::text::source_bytes(t);
        let (a,_,e)=one_board(t,d,0);
        crate::text::board_bytes(t,a,e,t.rows@[0].0@);
        assert(t.rows@[0].0@.len()>=5);
        assert(t.hyp.0@[0]==40);
    }
    let mut w=alloc::vec::Vec::new();
    let mut s=alloc::vec::Vec::new();
    append(&mut w,stem);
    append(&mut w,&crate::WITNESS);
    append(&mut s,stem);
    append(&mut s,&crate::SOUND);
    let labels=[crate::reader::Cursor(w.as_slice()),crate::reader::Cursor(s.as_slice())];
    let rows=[t.rows[0],t.rows[0]];
    let mut src=alloc::vec::Vec::new();
    append(&mut src,crate::GENESIS.as_slice());
    append_statement(&mut src,labels[0].0,t.hyp.0,rows[0].0);
    append_statement(&mut src,labels[1].0,t.hyp.0,rows[1].0);
    RowBytes{source:src,witness:w,sound:s}
}

// Open the exact buffers passed to the row constructor. A merely
// existential view cannot supply its input slices.
pub fn open_row<'a>(t:Expected<'a>,bytes:&'a RowBytes,labels:&'a [crate::reader::Cursor<'a>;2],
    rows:&'a [crate::reader::Cursor<'a>;2],Ghost(d):Ghost<Seq<Definition>>,Ghost(stem):Ghost<Seq<u8>>)
    ->(u:Expected<'a>)
    requires crate::reference::established(crate::GENESIS@),
        crate::text::canonical_text(t),t.bodies@.len()==126,fixed_library(t,d),
        crate::text::short_names(t),crate::text::row_stem(stem),template_bytes(t,stem,*bytes),
        labels[0].0@==bytes.witness@,labels[1].0@==bytes.sound@,
        rows[0].0@==t.rows@[0].0@,rows[1].0@==t.rows@[0].0@,
    ensures row_template(t,u,d,stem),u.source.0@==bytes.source@,
{
    let u=Expected{source:crate::reader::Cursor(bytes.source.as_slice()),names:t.names,bodies:t.bodies,
        labels:labels.as_slice(),hyp:t.hyp,rows:rows.as_slice()};
    proof {
        crate::text::fixed_theorems(t);
        let (a,h,e)=one_board(t,d,0);
        reveal_with_fuel(crate::text::theorems,3);
        assert(ext_equal(bytes.source@,crate::GENESIS@+crate::text::theorems(u,0)));
        crate::text::write_row(t,u,stem);
        crate::text::fixed_theorems(u);
        transfer_library(t,u,d);
        assert forall |k:int| 0<=k<u.rows@.len() implies #[trigger] crate::file::conclusion(u,d,k) by {
            if k==0 {} else {assert(k==1);}
            assert(u.rows@[k].0@==t.rows@[0].0@);
            assert(conclusion_at(u,d,k,a,h,e));
        }
        assert(complete_library(u,d));
        assert(fixed_library(u,d));
        assert(ext_equal(crate::WITNESS@,seq![95u8,119u8,105u8,116u8,110u8,101u8,115u8,115u8]));
        assert(ext_equal(crate::SOUND@,seq![95u8,115u8,111u8,117u8,110u8,100u8]));
        assert(row_template(t,u,d,stem));
    }
    u
}

fn paired_source(t:Expected,x:&[u8],y:&[u8],Ghost(d):Ghost<Seq<Definition>>,
    Ghost(a):Ghost<Seq<App>>,Ghost(b):Ghost<Seq<App>>)->(src:alloc::vec::Vec<u8>)
    requires crate::text::canonical_text(t),crate::text::source(t),fixed_library(t,d),
        t.bodies@.len()==126,t.labels@.len()==2,
        crate::file::derivation(t,d,x@,a,66,67),crate::file::derivation(t,d,y@,b,66,67),
    ensures src@==crate::text::two_statements(t.labels@[0].0@,t.labels@[1].0@,x@,y@),
        sized_reference(t) && x.len()<=1737 && y.len()<=1737 ==> sized_pair(src@),
        exists |u:Expected| #[trigger] crate::text::replaced(t,u,x@,y@) &&
            crate::text::canonical_text(u) && fixed_library(u,d) && crate::file::expanded(u)
            && crate::pairing(u.labels@)==crate::pairing(t.labels@),
{
    proof {
        crate::text::board_bytes(t,a,67,x@);
        crate::text::board_bytes(t,b,67,y@);
        crate::text::source_bytes(t);
        assert(x@.len()>=5 && y@.len()>=5);
        crate::text::board_bytes(t,a,66,t.hyp.0@);
        assert(t.hyp.0@[0]==40);
        assert(x@[0]==40 && y@[0]==40);
        crate::text::fixed_theorems(t);
        assert(crate::text::literal_board(64).len()==197);
    }
    let mut src=alloc::vec::Vec::new();
    append(&mut src,crate::GENESIS.as_slice());
    append_statement(&mut src,t.labels[0].0,t.hyp.0,x);
    append_statement(&mut src,t.labels[1].0,t.hyp.0,y);
    assert(ext_equal(src@.take(crate::GENESIS@.len() as int),crate::GENESIS@));
    let rows=[crate::reader::Cursor(x),crate::reader::Cursor(y)];
    let u=Expected{source:crate::reader::Cursor(src.as_slice()),names:t.names,bodies:t.bodies,
        labels:t.labels,hyp:t.hyp,rows:rows.as_slice()};
    proof {
        assert(crate::text::replaced(t,u,x@,y@));
        build_pair(t,u,d,a,x@,b,y@);
        assert(exists |v:Expected| #[trigger] crate::text::replaced(t,v,x@,y@) &&
            crate::text::canonical_text(v) && fixed_library(v,d) && crate::file::expanded(v)
            && crate::pairing(v.labels@)==crate::pairing(t.labels@));
    }
    src
}

// Disjoint pairs must all start and end with no pending witness.
proof fn paired_prefix(u:Expected,parts:Seq<Expected>,n:int)
    requires 0<=n<=parts.len(),u.labels@.len()==2*parts.len(),
        forall |i:int| 0<=i<parts.len() ==> crate::text::at_pair(u,#[trigger] parts[i],i)
            && crate::pairing(parts[i].labels@)==Some(None),
    ensures crate::pairing(u.labels@.take(2*n))==Some(None),
    decreases n,
{
    reveal_with_fuel(crate::pairing,3);
    if n>0 {
        let k=2*n-2;
        let p=parts[n-1];
        paired_prefix(u,parts,n-1);
        crate::text::fixed_theorems(p);
        let prefix=u.labels@.take(k+2);
        assert(p.labels@.len()==2);
        assert(ext_equal(prefix.take(k+1).take(k),u.labels@.take(k)));
        assert(crate::pairing(prefix.take(k+1))==crate::pairing(p.labels@.take(1)));
        assert(crate::pairing(prefix)==crate::pairing(p.labels@));
    }
}

proof fn one_board(p:Expected,d:Seq<Definition>,k:int)
    ->(r:(Seq<App>,usize,usize))
    requires crate::text::canonical_text(p),p.bodies@.len()==126,fixed_library(p,d),0<=k<p.rows@.len(),
    ensures conclusion_at(p,d,k,r.0,r.1,r.2),crate::text::board_field(p.rows@[k].0@),
{
    crate::text::fixed_theorems(p);
    assert(crate::file::conclusion(p,d,k));
    let (a,h,e)=choose |a:Seq<App>,h:usize,e:usize| #[trigger] conclusion_at(p,d,k,a,h,e);
    crate::text::board_bytes(p,a,e,p.rows@[k].0@);
    (a,h,e)
}

// Adding a pair appends exactly its two statements. The remainder is
// the suffix of the combined target starting at the next statement.
proof fn joined_prefix(u:Expected,parts:Seq<Expected>,rows:Seq<Seq<u8>>,n:int)
    requires 0<=n<=parts.len()==rows.len(),u.labels@.len()==u.rows@.len()==2*parts.len(),
        forall |i:int| 0<=i<parts.len() ==> crate::text::at_pair(u,#[trigger] parts[i],i)
            && rows[i]==parts[i].source.0@,
    ensures join_rows(rows.take(n))+crate::text::theorems(u,2*n)
        ==crate::GENESIS@+crate::text::theorems(u,0),
    decreases n,
{
    if n==0 {
        assert(ext_equal(rows.take(n),Seq::<Seq<u8>>::empty()));
    } else {
        joined_prefix(u,parts,rows,n-1);
        let p=parts[n-1];
        let k=2*n-2;
        crate::text::fixed_theorems(p);
        let pair=crate::text::theorems(p,0);
        let rest=crate::text::theorems(u,2*n);
        reveal_with_fuel(crate::text::theorems,3);
        assert(ext_equal(crate::text::theorems(u,k),pair+rest));
        assert(ext_equal(rows[n-1].skip(crate::GENESIS@.len() as int),pair));
        assert(ext_equal(rows.take(n).drop_last(),rows.take(n-1)));
        assert(rows.take(n).last()==rows[n-1]);
        assert(ext_equal(join_rows(rows.take(n))+rest,
            join_rows(rows.take(n-1))+crate::text::theorems(u,k)));
    }
}

// Parts contain the actual theorem bodies. No binary proof for u is
// assumed; this conclusion concerns MM0 text, pairing and expansion.
pub proof fn assemble(t:Expected,u:Expected,d:Seq<Definition>,parts:Seq<Expected>,rows:Seq<Seq<u8>>)
    requires crate::text::canonical_text(t),fixed_library(t,d),t.bodies@.len()==126,
        u.names@==t.names@,u.bodies@==t.bodies@,u.hyp.0@==t.hyp.0@,
        0<u.rows@.len()==2*parts.len(),u.labels@.len()==u.rows@.len(),
        crate::text::unique_names(u.labels@),
        rows.len()==parts.len()<=4096,u.source.0@==join_rows(rows),
        forall |i:int| 0<=i<parts.len() ==> crate::text::at_pair(u,#[trigger] parts[i],i)
            && fixed_library(parts[i],d) && crate::pairing(parts[i].labels@)==Some(None)
            && parts[i].source.0@==rows[i] && sized_pair(rows[i]),
    ensures crate::text::canonical_text(u),fixed_library(u,d),crate::file::expanded(u),
        crate::pairing(u.labels@)==Some(None),u.source.0@.len()<=16777216,
        u.source.0@==crate::GENESIS@+crate::text::theorems(u,0),
{
    assert forall |i:int| 0<=i<rows.len() implies sized_pair(#[trigger] rows[i]) by {
        assert(crate::text::at_pair(u,parts[i],i));
    }
    target_size(rows);
    joined_prefix(u,parts,rows,parts.len() as int);
    assert(ext_equal(rows.take(parts.len() as int),rows));
    assert(ext_equal(join_rows(rows)+crate::text::theorems(u,2*(parts.len() as int)),u.source.0@));
    crate::text::fixed_theorems(t);
    assert forall |k:int| 0<=k<u.rows@.len() implies crate::text::board_field(#[trigger] u.rows@[k].0@) by {
        let p=parts[k/2];
        assert(crate::text::at_pair(u,p,k/2));
        one_board(p,d,k%2);
        assert(u.rows@[k].0@==p.rows@[k%2].0@);
    }
    crate::text::write_many(t,u,parts);
    paired_prefix(u,parts,parts.len() as int);
    assert(ext_equal(u.labels@.take(2*(parts.len() as int)),u.labels@));
    assert forall |k:int| 0<=k<u.rows@.len() implies #[trigger] crate::file::conclusion(u,d,k) by {
        let p=parts[k/2];
        assert(crate::text::at_pair(u,p,k/2));
        crate::text::fixed_theorems(p);
        let (a,h,e)=one_board(p,d,k%2);
        assert(u.rows@[k].0@==p.rows@[k%2].0@);
        crate::text::move_spelling(a,p,u,129,0,p.hyp.0@,seq![h]);
        crate::text::move_spelling(a,p,u,129,0,p.rows@[k%2].0@,seq![e]);
        assert(conclusion_at(u,d,k,a,h,e));
    }
    transfer_library(t,u,d);
    assert(complete_library(u,d));
    reveal(crate::file::expanded);
}

// A different two-row target reuses only the fixed definitions. In
// particular no conclusion of the reference file is copied to the target.
proof fn transfer_library(t:Expected,u:Expected,d:Seq<Definition>)
    requires crate::text::canonical_text(t),crate::text::canonical_text(u),
        t.bodies@.len()==126,u.bodies@.len()==126,complete_library(t,d),
    ensures crate::file::library(u,d),d.len()==126,
{
    crate::text::same_genesis(t,u);
    assert forall |i:int| 0<=i<d.len() implies #[trigger] crate::file::definition_at(u,d,i) by {
        let v=d[i];
        assert(crate::file::definition_at(t,d,i));
        crate::text::move_spelling(v.arena,t,u,i+3,v.vars,t.bodies@[i].0@,seq![v.root]);
        assert(t.bodies@[i].0@==u.bodies@[i].0@);
    }
}

proof fn transfer_board(t:Expected,u:Expected,d:Seq<Definition>,a:Seq<App>,k:int)
    requires crate::text::canonical_text(t),crate::text::canonical_text(u),
        t.names@.len()==129,u.names@.len()==129,t.hyp.0@==u.hyp.0@,0<=k<u.rows@.len(),
        crate::file::derivation(t,d,u.rows@[k].0@,a,66,67),
    ensures conclusion_at(u,d,k,a,66,67),crate::file::conclusion(u,d,k),
{
    crate::text::move_spelling(a,t,u,129,0,t.hyp.0@,seq![66usize]);
    crate::text::move_spelling(a,t,u,129,0,u.rows@[k].0@,seq![67usize]);
    assert(conclusion_at(u,d,k,a,66,67));
}

pub proof fn transfer_pair(t:Expected,u:Expected,d:Seq<Definition>,first:Seq<u8>,second:Seq<u8>,
    a:Seq<App>,x:Seq<u8>,b:Seq<App>,y:Seq<u8>)
    requires crate::text::canonical_text(t),crate::text::canonical_text(u),
        t.bodies@.len()==126,fixed_library(t,d),
        u.source.0@==crate::text::two_statements(first,second,x,y),
        forall |i:int| 0<=i<first.len() ==> #[trigger] first[i]!=58,
        forall |i:int| 0<=i<second.len() ==> #[trigger] second[i]!=58,
        crate::file::derivation(t,d,x,a,66,67),crate::file::derivation(t,d,y,b,66,67),
    ensures u.labels@[0].0@==first,u.labels@[1].0@==second,
        u.rows@.len()==2,u.rows@[0].0@==x,u.rows@[1].0@==y,
        fixed_library(u,d),crate::file::expanded(u),
        conclusion_at(u,d,0,a,66,67),conclusion_at(u,d,1,b,66,67),
{
    crate::text::read_two(t,u,first,second,a,67,x,b,67,y);
    transfer_library(t,u,d);
    transfer_board(t,u,d,a,0);
    transfer_board(t,u,d,b,1);
    assert forall |k:int| 0<=k<u.rows@.len() implies #[trigger] crate::file::conclusion(u,d,k) by {
        assert(k==0 || k==1);
    }
    assert(complete_library(u,d));
    reveal(crate::file::expanded);
}

pub proof fn build_pair(t:Expected,u:Expected,d:Seq<Definition>,
    a:Seq<App>,x:Seq<u8>,b:Seq<App>,y:Seq<u8>)
    requires crate::text::canonical_text(t),fixed_library(t,d),
        crate::text::replaced(t,u,x,y),
        crate::file::derivation(t,d,x,a,66,67),crate::file::derivation(t,d,y,b,66,67),
    ensures crate::text::canonical_text(u),fixed_library(u,d),crate::file::expanded(u),
        conclusion_at(u,d,0,a,66,67),conclusion_at(u,d,1,b,66,67),
        crate::pairing(u.labels@)==crate::pairing(t.labels@),
{
    crate::text::write_two(t,u,a,67,x,b,67,y);
    transfer_pair(t,u,d,t.labels@[0].0@,t.labels@[1].0@,a,x,b,y);
}

// All rows here use two applications of the same logic board. The
// caller binds the source opcode and the original, resolved operands.
pub open spec fn logic_slots(op:u64,refs:u64,x:u64,y:u64,z:u64)->bool {
    ||| boards::valid(op,refs,y,z)
    ||| boards::address_domain(op,refs,x,y,z)
    ||| (op==21 || 25<=op<=27) && direct_slots(op,refs,y,z)
}

pub open spec fn logic_inputs(op:u64,x:u64,y:u64)->(int,u64,u64) {
    if boards::supported(op) {(5int,boards::source(op,x,y),boards::mask(op,y))}
    else if op==21 || 25<=op<=27 {(logic_family(op),x,y)}
    else {boards::address_inputs(op,x,y)}
}

pub open spec fn constructed(t:Expected,u:Expected,d:Seq<Definition>,s:Seq<u8>)->bool {
    &&& u.source.0@==s && crate::text::canonical_text(u)
    &&& u.names@==t.names@ && u.bodies@==t.bodies@ && u.hyp.0@==t.hyp.0@
    &&& u.rows@.len()==2 && u.labels@==t.labels@ && u.labels@.len()==2
    &&& fixed_library(u,d) && crate::file::expanded(u)
}

pub fn logic_source(t:Expected,p:&alloc::vec::Vec<usize>,op:u64,x:u64,y:u64,
    Ghost(d):Ghost<Seq<Definition>>,Ghost(refs):Ghost<u64>,Ghost(z):Ghost<u64>)
    ->(src:alloc::vec::Vec<u8>)
    requires crate::text::canonical_text(t),crate::text::source(t),fixed_library(t,d),
        t.bodies@.len()==126,t.labels@.len()==2,projections(d,p@),
        logic_slots(op,refs,x,y,z),
    ensures sized_reference(t) ==> sized_pair(src@), ({
        let (h,a,b)=logic_inputs(op,x,y);
        let out=logic_value(h,a,b);
        &&& logic_pack(d,h,a,b,0)==out
        &&& exists |u:Expected| #[trigger] constructed(t,u,d,src@) && (
            if boards::supported(op) {boards::pair(u,0,op,refs,x,y,z,out)}
            else if op==21 || 25<=op<=27 {logic_row(u,0,op,refs,x,y,z,out)}
            else {boards::address_pair(u,0,op,refs,x,y,z,out)})
    }),
{
    let (base,a,b)=boards::route(op,x,y,Ghost(refs),Ghost(z));
    let ghost h=base as int;
    assert(base==5 || base==9 || base==13);
    let cells=logic_instance(base,a,b,p,Ghost(t),Ghost(d));
    assert forall |j:int| 0<=j<64 implies inline_id(#[trigger] bit_ids(h,a,b)[j]) by {
        bit_choice(h,a,b,j as usize);
    }
    let body=board_data(t,&cells,Ghost(d),Ghost(bit_ids(h,a,b)));
    let ghost out=logic_value(h,a,b);
    proof {
        spell_logic(t,d,cells@,LogicWord{base:h,x:a,y:b,value:out},0);
        pack_suffix(t,d,h,a,b,0);
    }
    let src=paired_source(t,body.as_slice(),body.as_slice(),Ghost(d),Ghost(cells@),Ghost(cells@));
    proof {
        let u=choose |u:Expected| #[trigger] crate::text::replaced(t,u,body@,body@)
            && crate::text::canonical_text(u) && fixed_library(u,d) && crate::file::expanded(u)
            && crate::pairing(u.labels@)==crate::pairing(t.labels@);
        assert(constructed(t,u,d,src@));
        same_logic_cells(t,u,LogicWord{base:h,x:a,y:b,value:out},0);
        assert(logic_pair(u,0,h,a,b,out));
        assert(if boards::supported(op) {boards::pair(u,0,op,refs,x,y,z,out)}
            else if op==21 || 25<=op<=27 {logic_row(u,0,op,refs,x,y,z,out)}
            else {boards::address_pair(u,0,op,refs,x,y,z,out)});
    }
    src
}

pub fn arithmetic_source(t:Expected,p:&alloc::vec::Vec<usize>,op:u64,x:u64,y:u64,
    Ghost(d):Ghost<Seq<Definition>>,Ghost(refs):Ghost<u64>,Ghost(z):Ghost<u64>)
    ->(src:alloc::vec::Vec<u8>)
    requires crate::text::canonical_text(t),crate::text::source(t),fixed_library(t,d),
        t.bodies@.len()==126,t.labels@.len()==2,projections(d,p@),
        op==22 || op==24 || op==32,direct_slots(op,refs,y,z),
    ensures sized_reference(t) ==> sized_pair(src@), ({
        let w=canonical(if op==32 {0u64} else {x},if op==32 {x} else {y},op!=22);
        &&& result(w)
        &&& exists |u:Expected| #[trigger] constructed(t,u,d,src@)
            && arithmetic_pair(u,0,op,refs,x,y,z,w,w.value)
    }),
{
    let l=if op==32 {0u64} else {x};
    let r=if op==32 {x} else {y};
    let sub=op!=22;
    let ghost w=canonical(l,r,sub);
    let (a,b)=arithmetic_instance(l,r,sub,p,Ghost(t),Ghost(d));
    proof {
        all_inputs(l,r,sub);
        assert forall |j:int| 0<=j<64 implies inline_id(#[trigger] add_ids(w,true)[j]) by {
            assert(encoded(w,j));
        }
        assert forall |j:int| 0<=j<64 implies inline_id(#[trigger] add_ids(w,false)[j]) by {
            assert(encoded(w,j));
        }
    }
    let first=board_data(t,&a,Ghost(d),Ghost(add_ids(w,true)));
    let second=board_data(t,&b,Ghost(d),Ghost(add_ids(w,false)));
    proof {
        spell_sum(t,d,a@,w,0);
        spell_arithmetic(t,d,b@,w,0);
    }
    let src=paired_source(t,first.as_slice(),second.as_slice(),Ghost(d),Ghost(a@),Ghost(b@));
    proof {
        let u=choose |u:Expected| #[trigger] crate::text::replaced(t,u,first@,second@)
            && crate::text::canonical_text(u) && fixed_library(u,d) && crate::file::expanded(u)
            && crate::pairing(u.labels@)==crate::pairing(t.labels@);
        assert(constructed(t,u,d,src@));
        same_cells(t,u,w,0);
        same_sum_text(t,u,w,0);
        assert(arithmetic_pair(u,0,op,refs,x,y,z,w,w.value));
    }
    src
}

proof fn same_sum_text(t:Expected,u:Expected,w:Word,i:int)
    requires t.names@==u.names@,0<=i<=64,
    ensures division::bits(t,division::sum_witness(w),w.value,i)
        ==division::bits(u,division::sum_witness(w),w.value,i),
    decreases 64-i,
{
    if i<64 {same_sum_text(t,u,w,i+1);}
}

// The receiver fixes the family, both input words and the candidate word.
// The two leaves of each call are complementary even on the unused branch.
pub struct LogicWord {
    pub base:int,
    pub x:u64,
    pub y:u64,
    pub value:u64,
}

pub open spec fn logic_args(t:Expected,p:int,tail:Seq<u8>)->Seq<u8> {
    t.names@[p].0@+seq![32u8]+(t.names@[1-p].0@+seq![32u8]+(seq![41u8,32u8]+tail))
}

pub open spec fn logic_cells(t:Expected,r:LogicWord,i:int)->Seq<u8>
    decreases 64-i,
{
    if i>=64 {seq![41u8]} else {
        let id=logic_id(r.base,r.x,r.y,i as usize);
        let p=((r.value>>(i as usize))&1) as int;
        call_text(t,id,logic_args(t,p,logic_cells(t,r,i+1)))
    }
}

pub open spec fn logic_request(t:Expected,k:int,r:LogicWord)->bool {
    &&& r.base==5 || r.base==9 || r.base==13
    &&& 0<=k<t.rows@.len()
    &&& t.rows@[k].0@==call_text(t,2,logic_cells(t,r,0))
}

proof fn logic_leaves(t:Expected,p:int,a:Seq<App>,j:usize,rest:Seq<usize>,tail:Seq<u8>)
    requires crate::text::clean_names(t.names@),0<=p<2,
        j<a.len()<=usize::MAX,rest.len()>0,a[j as int].args@.len()==2,
        forall |q:int| 0<=q<2 ==> #[trigger] a[j as int].args@[q]<j,
        crate::text::spells(a,t.names@,0,logic_args(t,p,tail),a[j as int].args@+seq![VAR]+rest),
    ensures crate::text::spells(a,t.names@,0,tail,rest),
        leaf(a,a[j as int].args@[0] as int,p),
        leaf(a,a[j as int].args@[1] as int,1-p),
{
    let xs=a[j as int].args@;
    let more=seq![VAR]+rest;
    let todo=seq![xs[1]]+more;
    let b=seq![41u8,32u8]+tail;
    crate::conversion::formal_marker();
    assert(ext_equal(xs+seq![VAR]+rest,seq![xs[0]]+todo));
    crate::text::read_leaf(a,t.names@,xs[0],todo,p,t.names@[1-p].0@+seq![32u8]+b);
    crate::text::read_leaf(a,t.names@,xs[1],more,1-p,b);
    crate::text::read_close(a,t.names@,0,rest,tail);
}

proof fn logic_selected(d:Seq<Definition>,a:Seq<App>,j:usize,id:int,p:int,q:int)
    requires j<a.len(),5<=id<17,id<d.len()+3,d[id-3].vars==2,
        head(d,id)==Some(q as usize),0<=q<2,0<=p<2,
        a[j as int].id==id,a[j as int].args@.len()==2,
        forall |k:int| 0<=k<2 ==> #[trigger] a[j as int].args@[k]<j,
        leaf(a,a[j as int].args@[0] as int,p),
        leaf(a,a[j as int].args@[1] as int,1-p),
    ensures (expand(d,a,0,j as int)==Some(0usize))==(p==q),
{
    crate::conversion::formal_marker();
    let child=a[j as int].args@[q] as int;
    assert(child<j);
    assert(expand(d,a,0,j as int)==expand(d,a,0,child));
    if p==q {
        assert(leaf(a,child,0));
        assert(expand(d,a,0,child)==Some(0usize));
    } else {
        assert(leaf(a,child,1));
        assert(expand(d,a,0,child)==Some(1usize));
    }
}

proof fn logic_scan(t:Expected,mmb:Seq<u8>,d:Seq<Definition>,r:LogicWord,
    a:Seq<App>,xs:Seq<usize>,i:int)
    requires crate::reference::established(crate::GENESIS@),crate::text::canonical_text(t),
        crate::file::accepted(mmb,t),complete_library(t,d),
        crate::text::clean_names(t.names@),t.names@.len()>=129,
        crate::machine::formed(a,t.names@.len() as int,0),a.len()<=usize::MAX,
        r.base==5 || r.base==9 || r.base==13,
        0<=i<=64,xs.len()+i==64,
        forall |p:int| 0<=p<xs.len() ==> #[trigger] xs[p]<a.len() && expand(d,a,0,xs[p] as int)==Some(0usize),
        crate::text::spells(a,t.names@,0,logic_cells(t,r,i),xs+seq![VAR]),
    ensures i<64 ==> r.value>>(i as usize)==logic_value(r.base,r.x,r.y)>>(i as usize),
        high(r.value as int,i)==division::read_output(d,a,xs),
    decreases 64-i,
{
    let x=r.value;
    let y=logic_value(r.base,r.x,r.y);
    let w=i as usize;
    if i<64 {
        let id=logic_id(r.base,r.x,r.y,w);
        let j=xs[0];
        let rest=xs.skip(1)+seq![VAR];
        let tail=logic_cells(t,r,i+1);
        let p=((x>>w)&1) as int;
        let q=((y>>w)&1) as int;
        logic_entry(t,mmb,d,r.base,r.x,r.y,w);
        crate::conversion::formal_marker();
        assert(ext_equal(seq![j]+rest,xs+seq![VAR]));
        crate::text::read_application(a,t.names@,0,j,rest,id,logic_args(t,p,tail));
        assert(((x>>w)&1)<=1 && ((y>>w)&1)<=1) by(bit_vector);
        logic_leaves(t,p,a,j,rest,tail);
        assert(crate::file::definition_at(t,d,id-3));
        logic_selected(d,a,j,id,p,q);
        assert(p==q);
        assert forall |k:int| 0<=k<xs.skip(1).len() implies
            #[trigger] xs.skip(1)[k]<a.len() && expand(d,a,0,xs.skip(1)[k] as int)==Some(0usize) by {
            assert(xs.skip(1)[k]==xs[k+1]);
        }
        logic_scan(t,mmb,d,r,a,xs.skip(1),i+1);
        division::trial_digit(x,i as u64);
        let k=i as u64;
        assert(((x>>w)&1)==(x>>k)%2u64) by(bit_vector) requires w==k;
        assert(division::construct::read_slot(d,id)==p);
        assert(high(x as int,i)==digit(x as int,i)+2*high(x as int,i+1));
        if w==63 {
            assert(x>>w==y>>w) by(bit_vector)
                requires w==63, (x>>w)&1==(y>>w)&1;
        } else {
            assert(x>>w==y>>w) by(bit_vector)
                requires w<63, x>>((w+1) as usize)==y>>((w+1) as usize), (x>>w)&1==(y>>w)&1;
        }
    } else {bound(x,64);}
}

proof fn same_logic_cells(t:Expected,u:Expected,r:LogicWord,i:int)
    requires same_names(t,u),t.names@.len()>=129,0<=i<=64,
        r.base==5 || r.base==9 || r.base==13,
    ensures logic_cells(t,r,i)==logic_cells(u,r,i),
    decreases 64-i,
{
    if i<64 {
        same_logic_cells(t,u,r,i+1);
        bit_choice(r.base,r.x,r.y,i as usize);
        let id=logic_id(r.base,r.x,r.y,i as usize);
        assert(t.names@[id].0@==u.names@[id].0@);
        let v=r.value;
        let w=i as usize;
        assert(((v>>w)&1)<=1) by(bit_vector);
        let p=((v>>w)&1) as int;
        assert(t.names@[p].0@==u.names@[p].0@);
        assert(t.names@[1-p].0@==u.names@[1-p].0@);
    }
}

pub proof fn logic_from_checked(target:Seq<u8>,mmb:Seq<u8>,n:usize,u:Expected,k:int,r:LogicWord)
    requires crate::checked(target,mmb,n),u.source.0@==target,
        crate::reference::established(crate::GENESIS@),
        crate::text::canonical_text(u),logic_request(u,k,r),
    ensures n==u.rows@.len(),r.value==logic_value(r.base,r.x,r.y),
        k%2==0 ==> r.value==division::checked_output(target,mmb,n,k/2),
{
    let t=division::checked_layout(target,mmb,n);
    crate::file::accepted_source(mmb,t);
    crate::text::checked_layout(t);
    crate::text::same_text(t,u);
    crate::text::names_clean(t);
    crate::text::primitive_names(t);
    same_logic_cells(t,u,r,0);
    assert(t.names@[2].0@==u.names@[2].0@);
    assert(logic_request(t,k,r));
    crate::file::inspect_expansion(t);
    let d=division::definitions(t);
    assert(crate::file::conclusion(t,d,k));
    let (a,h,e)=choose |a:Seq<App>,h:usize,e:usize| #[trigger] conclusion_at(t,d,k,a,h,e);
    crate::conversion::formal_marker();
    let xs=a[e as int].args@;
    assert(ext_equal(seq![e]+seq![],seq![e]));
    crate::text::read_application(a,t.names@,0,e,seq![],2,logic_cells(t,r,0));
    assert(ext_equal(xs+seq![VAR]+seq![],xs+seq![VAR]));
    logic_scan(t,mmb,d,r,a,xs,0);
    if k%2==0 {
        division::output_at(target,mmb,n,k/2);
        assert(k==2*(k/2));
        assert(division::witness_value(t,d,k)==r.value);
    }
    let x=r.value;
    let y=logic_value(r.base,r.x,r.y);
    assert(x>>0usize==x && y>>0usize==y) by(bit_vector);
}

// Rebuild a bitwise board from its input-selected definition heads.
// Both theorem bodies use the same 64 calls in this format.
pub open spec fn logic_pack(d:Seq<Definition>,base:int,x:u64,y:u64,i:int)->int
    decreases 64-i,
{
    if i>=64 {0} else {
        let id=logic_id(base,x,y,i as usize);
        division::construct::read_slot(d,id)+2*logic_pack(d,base,x,y,i+1)
    }
}

proof fn pack_suffix(t:Expected,d:Seq<Definition>,base:int,x:u64,y:u64,i:int)
    requires fixed_library(t,d),base==5 || base==9 || base==13,0<=i<=64,
    ensures logic_pack(d,base,x,y,i)==high(logic_value(base,x,y) as int,i),
    decreases 64-i,
{
    let v=logic_value(base,x,y);
    if i==64 {bound(v,i);} else {
        pack_suffix(t,d,base,x,y,i+1);
        bit_choice(base,x,y,i as usize);
        let id=logic_id(base,x,y,i as usize);
        assert(head(d,id)==Some(expected_slot(id) as usize));
        let w=i as usize;
        let k=i as u64;
        division::trial_digit(v,k);
        assert(((v>>w)&1)==(v>>k)%2u64) by(bit_vector) requires w==k;
        assert(division::construct::read_slot(d,id)==digit(v as int,i));
        assert(high(v as int,i)==digit(v as int,i)+2*high(v as int,i+1));
    }
}

pub open spec fn logic_pair(t:Expected,row:int,base:int,x:u64,y:u64,z:u64)->bool {
    let r=LogicWord{base,x,y,value:z};
    &&& logic_request(t,2*row,r)
    &&& logic_request(t,2*row+1,r)
}

pub proof fn replay_logic(t:Expected,m:Seq<u8>,row:int,base:int,x:u64,y:u64)
    -> (d:Seq<Definition>)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,t.rows@.len() as usize),crate::text::canonical_text(t),
        crate::reference::verified_prefix(t,m),base==5 || base==9 || base==13,
    ensures fixed_library(t,d),({
        let z=logic_pack(d,base,x,y,0);
        &&& z==logic_value(base,x,y)
        &&& logic_pair(t,row,base,x,y,z as u64) <==>
            (exists |v:u64| #[trigger] logic_pair(t,row,base,x,y,v))
        &&& forall |v:u64| #[trigger] logic_pair(t,row,base,x,y,v) ==>
            v==z && v==division::checked_output(t.source.0@,m,t.rows@.len() as usize,row)
    }),
{
    let d=choose |d:Seq<Definition>| #[trigger] fixed_library(t,d);
    pack_suffix(t,d,base,x,y,0);
    let z=logic_pack(d,base,x,y,0);
    assert forall |v:u64| #[trigger] logic_pair(t,row,base,x,y,v) implies
        v==z && v==division::checked_output(t.source.0@,m,t.rows@.len() as usize,row) by {
        logic_from_checked(t.source.0@,m,t.rows@.len() as usize,t,2*row,LogicWord{base,x,y,value:v});
    }
    if logic_pair(t,row,base,x,y,z as u64) {
        assert(exists |v:u64| #[trigger] logic_pair(t,row,base,x,y,v));
    }
    d
}

// The family loses the distinction between set intersection and bitwise AND.
// Only an independently bound source can supply the original opcode and slots.
pub open spec fn logic_family(op:u64)->int {
    if op==21 || op==25 {5} else if op==26 {9} else if op==27 {13} else {-1}
}

pub open spec fn logic_row(t:Expected,row:int,op:u64,refs:u64,x:u64,y:u64,unused:u64,v:u64)->bool {
    &&& op==21 || 25<=op<=27
    &&& direct_slots(op,refs,y,unused)
    &&& logic_pair(t,row,logic_family(op),x,y,v)
}

pub proof fn direct_logic(t:Expected,m:Seq<u8>,row:int,op:u64,refs:u64,x:u64,y:u64,unused:u64)
    -> (d:Seq<Definition>)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,t.rows@.len() as usize),crate::text::canonical_text(t),
        crate::reference::verified_prefix(t,m),op==21 || 25<=op<=27,
    ensures fixed_library(t,d),({
        let base=logic_family(op);
        let z=logic_pack(d,base,x,y,0);
        &&& z==if op==26 {x|y} else if op==27 {x^y} else {x&y}
        &&& logic_row(t,row,op,refs,x,y,unused,z as u64) <==>
            (exists |v:u64| #[trigger] logic_row(t,row,op,refs,x,y,unused,v))
        &&& forall |v:u64| #[trigger] logic_row(t,row,op,refs,x,y,unused,v) ==>
            v==z && v==division::checked_output(t.source.0@,m,t.rows@.len() as usize,row)
    }),
{
    let d=replay_logic(t,m,row,logic_family(op),x,y);
    let z=logic_pack(d,logic_family(op),x,y,0) as u64;
    if logic_row(t,row,op,refs,x,y,unused,z) {
        assert(exists |v:u64| #[trigger] logic_row(t,row,op,refs,x,y,unused,v));
    }
    d
}

proof fn read_combined(t:Expected,d:Seq<Definition>,id:int,s:int,f:int)
    requires crate::text::clean_names(t.names@),113<=id<129,id<t.names@.len(),id<d.len()+3,
        crate::file::definition_at(t,d,id-3),89<=s<97,97<=f<113,
        t.bodies@[id-3].0@==combined_text(t,s,f),
    ensures compose(d[id-3],s,f),
{
    let b=d[id-3];
    let a=b.arena;
    let args=a[b.root as int].args@;
    let left=args[0];
    let right=args[1];
    let last=seq![41u8,32u8]+seq![41u8];
    let rhs=call_text(t,f,two_formals(4,2,last));
    let lhs=call_text(t,f,two_formals(4,0,seq![41u8,32u8]+rhs));
    crate::conversion::formal_marker();
    assert(ext_equal(seq![b.root]+seq![],seq![b.root]));
    crate::text::read_application(a,t.names@,4,b.root,seq![],s,lhs);
    assert(b.root>=4 && args.len()==2);
    let tail=seq![right]+seq![VAR];
    assert(ext_equal(seq![left]+tail,args+seq![VAR]+seq![]));
    read_pair(t,d,id,left,tail,f,0,seq![41u8,32u8]+rhs);
    crate::text::read_close(a,t.names@,4,tail,rhs);
    read_pair(t,d,id,right,seq![VAR],f,2,last);
    assert forall |i:int| 0<=i<4 implies #[trigger] leaf(a,i,VAR as int) by {
        assert(a[i].id==VAR);
    }
}

pub proof fn tables_from_text(t:Expected,d:Seq<Definition>)
    requires crate::text::source(t),complete_library(t,d),table_sources(t),
    ensures tables(d),
{
    crate::text::names_clean(t);
    assert forall |v:int| 0<=v<2 implies #[trigger] selector(d[v],v) by {
        let b=d[v];
        assert(crate::file::definition_at(t,d,v));
        assert(ext_equal(seq![b.root]+seq![],seq![b.root]));
        assert(ext_equal(t.bodies@[v].0@,crate::text::formal_text(2,v)+seq![]));
        crate::text::read_formal(b.arena,t.names@,2,v+3,b.root,seq![],v,seq![]);
    }
    assert(selector(d[0],0) && selector(d[1],1));
    assert forall |k:int,sub:bool| 0<=k<8 implies #[trigger] column_defs(d,k,sub) by {
        let s=89+k;
        let f=flag_id(k,sub);
        let p=pair_id(k,sub);
        assert(t.bodies@[86+k].0@==table_text(t,sum_wire(k)));
        assert(crate::file::definition_at(t,d,s-3));
        assert(crate::file::definition_at(t,d,f-3));
        assert(crate::file::definition_at(t,d,p-3));
        read_table(t,d,s,sum_wire(k));
        read_table(t,d,f,flag_wire(k,sub));
        read_combined(t,d,p,s,f);
    }
}

// The independent receiver fixes a row and operands. A proposed result
// and intermediate flags are untrusted. The template constrains syntax
// and linkage only, without requiring any arithmetic equality.
pub open spec fn request(t:Expected,k:int,x:u64,y:u64,sub:bool,r:Word)->bool {
    &&& 0<=k<t.rows@.len()
    &&& r.left==x && r.right==y && r.sub==sub
    &&& links(r) && t.rows@[k].0@==board_text(t,r)
}

// Two different positions cannot both claim ok, even if the selector
// would never visit the extra position when unfolding this board.
pub proof fn one_choice(a:Seq<App>,j:int,r:Word,i:int,p:int,q:int)
    requires links(r),0<=i<64,cell(a,j,r,i),0<=p<4,0<=q<4,
        a[a[j].args@[p] as int].id==0,a[a[j].args@[q] as int].id==0,
    ensures p==q,p==outputs(r,i),
        i==0 ==> (a[j].id as int - pair_id(0,r.sub))%2==0,
{
    let args=a[j].args@;
    assert(args[p]<j && args[q]<j);
    if p!=outputs(r,i) {assert(leaf(a,args[p] as int,1));}
    if q!=outputs(r,i) {assert(leaf(a,args[q] as int,1));}
}

spec fn same_names(t:Expected,u:Expected)->bool {
    &&& t.names@.len()==u.names@.len()
    &&& forall |i:int| 0<=i<t.names@.len() ==> (#[trigger] t.names@[i]).0@==u.names@[i].0@
}

// The tables only refer to symbols in genesis. Additional declarations
// need not agree when comparing two independently checked files.
spec fn prefix_names(t:Expected,u:Expected)->bool {
    &&& t.names@.len()>=129 && u.names@.len()>=129
    &&& forall |i:int| 0<=i<129 ==> (#[trigger] t.names@[i]).0@==u.names@[i].0@
}

proof fn same_args(t:Expected,u:Expected,r:Word,i:int,k:int,b:Seq<u8>)
    requires prefix_names(t,u),0<=k<=4,
    ensures args_text(t,r,i,k,b)==args_text(u,r,i,k,b),
    decreases 4-k,
{
    if k<4 {
        same_args(t,u,r,i,k+1,b);
        let id=if k==outputs(r,i){0int}else{1int};
        assert(t.names@[id].0@==u.names@[id].0@);
    }
}

proof fn same_cells(t:Expected,u:Expected,r:Word,i:int)
    requires same_names(t,u),t.names@.len()>=129,0<=i<=64,links(r),
    ensures cells_text(t,r,i)==cells_text(u,r,i),
    decreases 64-i,
{
    if i<64 {
        same_cells(t,u,r,i+1);
        same_args(t,u,r,i,0,cells_text(t,r,i+1));
        let id=pair_id(inputs(r,i),r.sub);
        assert(113<=id<=128);
        assert(t.names@[id].0@==u.names@[id].0@);
    }
}

// The reference may have different extension definitions and theorems.
pub proof fn same_tables(t:Expected,u:Expected)
    requires crate::text::canonical_text(t),crate::text::canonical_text(u),table_sources(u),
    ensures table_sources(t),
{
    crate::text::same_genesis(t,u);
    assert forall |k:int| 0<=k<8 implies ({
        &&& (#[trigger] t.bodies@[86+k]).0@==table_text(t,sum_wire(k))
        &&& t.bodies@[94+k].0@==table_text(t,flag_wire(k,true))
        &&& t.bodies@[102+k].0@==table_text(t,flag_wire(k,false))
        &&& t.bodies@[110+k].0@==combined_text(t,89+k,105+k)
        &&& t.bodies@[118+k].0@==combined_text(t,89+k,97+k)
    }) by {
        assert(u.bodies@[86+k].0@==table_text(u,sum_wire(k)));
        assert(t.names@[3].0@==u.names@[3].0@ && t.names@[4].0@==u.names@[4].0@);
        assert(t.names@[89+k].0@==u.names@[89+k].0@);
        assert(t.names@[97+k].0@==u.names@[97+k].0@);
        assert(t.names@[105+k].0@==u.names@[105+k].0@);
    }
}

// The receiver supplies one independent canonical layout. The target
// bytes must match exactly, but no expansion or derivation is required
// of that layout. The proof stream supplies those facts separately.
pub proof fn from_checked(target:Seq<u8>,mmb:Seq<u8>,n:usize,u:Expected,k:int,x:u64,y:u64,sub:bool,r:Word)
    requires crate::checked(target,mmb,n),u.source.0@==target,
        crate::reference::established(crate::GENESIS@),
        crate::text::canonical_text(u),request(u,k,x,y,sub,r),
    ensures n==u.rows@.len(),result(r),r==canonical(x,y,sub),
        sub && x==0 ==> r.value==(-(y as int))%18446744073709551616int,
        sub && x==0 ==> (r.flags[64]==1)==(y!=0),
{
    let t=choose |t:Expected| t.source.0@==target && t.rows@.len()==n
        && #[trigger] crate::file::accepted(mmb,t) && crate::file::expanded(t)
        && crate::pairing(t.labels@)==Some(None)
        && crate::text::fixed(t) && crate::text::unique_names(t.names@) && crate::text::unique_names(t.labels@);
    crate::file::accepted_source(mmb,t);
    crate::text::checked_layout(t);
    crate::text::same_text(t,u);
    let reference=choose |v:Expected| crate::text::canonical_text(v) && #[trigger] table_sources(v)
        && crate::reference::spelling(v);
    same_tables(t,reference);
    same_cells(t,u,r,0);
    assert(t.names@[2].0@==u.names@[2].0@);
    assert(request(t,k,x,y,sub,r));
    from_text(t,mmb,k,r);
}

// Direct columns take resolved x and y, together with the source's
// reference mask. An unused position must be a literal zero. Resolving
// an earlier row to zero cannot discharge that obligation.
pub open spec fn direct_slots(op:u64,refs:u64,y:u64,z:u64)->bool {
    &&& z==0
    &&& if op==32 {refs<2 && y==0} else {refs<4}
}

pub proof fn unused_slots(op:u64,refs:u64,y:u64,z:u64)
    ensures direct_slots(op,refs,y,z) <==> (
        refs<8 && refs&4==0 && z==0 && (op==32 ==> refs&2==0 && y==0)
    ),
{
    assert((refs<4)==(refs<8 && refs&4==0)) by(bit_vector);
    assert((refs<2)==(refs<4 && refs&2==0)) by(bit_vector);
}

pub open spec fn arithmetic_pair(t:Expected,row:int,op:u64,refs:u64,x:u64,y:u64,z:u64,
    w:Word,v:u64)->bool {
    &&& op==22 || op==24 || op==32
    &&& direct_slots(op,refs,y,z)
    &&& 0<=row
    &&& request(t,2*row+1,if op==32 {0u64} else {x},if op==32 {x} else {y},op!=22,w)
    &&& t.rows@[2*row].0@==call_text(t,2,division::bits(t,division::sum_witness(w),v,0))
}

pub open spec fn arithmetic_word(d:Seq<Definition>,op:u64,x:u64,y:u64)->Word {
    if op==32 {division::construct::replay_word(d,0,x,true)}
    else {division::construct::replay_word(d,x,y,op==24)}
}

proof fn arithmetic_unique(t:Expected,m:Seq<u8>,row:int,op:u64,refs:u64,x:u64,y:u64,z:u64,
    a:Word,v:u64)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,t.rows@.len() as usize),crate::text::canonical_text(t),
        arithmetic_pair(t,row,op,refs,x,y,z,a,v),
    ensures a==canonical(if op==32 {0u64} else {x},if op==32 {x} else {y},op!=22),
        v==a.value,v==division::checked_output(t.source.0@,m,t.rows@.len() as usize,row),
{
    let l=if op==32 {0u64} else {x};
    let r=if op==32 {x} else {y};
    from_checked(t.source.0@,m,t.rows@.len() as usize,t,2*row+1,l,r,op!=22,a);
    division::sum_output(t,m,row,a,v);
}

pub proof fn direct_arithmetic(t:Expected,m:Seq<u8>,row:int,op:u64,refs:u64,x:u64,y:u64,z:u64)
    -> (d:Seq<Definition>)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,t.rows@.len() as usize),crate::text::canonical_text(t),
        crate::reference::verified_prefix(t,m),op==22 || op==24 || op==32,
    ensures fixed_library(t,d),({
        let w=arithmetic_word(d,op,x,y);
        &&& links(w) && result(w)
        &&& w.value==(if op==32 {-(x as int)} else if op==24 {x-y} else {x+y})%18446744073709551616int
        &&& w.flags[64]==1 <==> (if op==32 {x!=0} else if op==24 {x<y} else {x+y>u64::MAX})
        &&& forall |j:int| 0<=j<64 ==> #[trigger] encoded(w,j)
        &&& arithmetic_pair(t,row,op,refs,x,y,z,w,w.value) <==>
            (exists |a:Word,v:u64| #[trigger] arithmetic_pair(t,row,op,refs,x,y,z,a,v))
        &&& forall |a:Word,v:u64| #[trigger] arithmetic_pair(t,row,op,refs,x,y,z,a,v) ==>
            a==w && v==w.value && v==division::checked_output(t.source.0@,m,t.rows@.len() as usize,row)
    }),
{
    let d=choose |d:Seq<Definition>| #[trigger] fixed_library(t,d);
    let l=if op==32 {0u64} else {x};
    let r=if op==32 {x} else {y};
    division::construct::replay_columns(t,d,l,r,op!=22);
    all_inputs(l,r,op!=22);
    let w=arithmetic_word(d,op,x,y);
    assert(w==canonical(l,r,op!=22));
    assert forall |a:Word,v:u64| #[trigger] arithmetic_pair(t,row,op,refs,x,y,z,a,v) implies
        a==w && v==w.value && v==division::checked_output(t.source.0@,m,t.rows@.len() as usize,row) by {
        arithmetic_unique(t,m,row,op,refs,x,y,z,a,v);
    }
    if arithmetic_pair(t,row,op,refs,x,y,z,w,w.value) {
        assert(exists |a:Word,v:u64| #[trigger] arithmetic_pair(t,row,op,refs,x,y,z,a,v));
    }
    d
}

}
