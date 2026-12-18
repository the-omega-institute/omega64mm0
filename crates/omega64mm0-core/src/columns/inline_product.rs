//! Interpret the two boards of one inline MM0 product in the same checked
//! library. The receiver must supply the original operands, row and wiring.
//! No executable code or acceptance rule is added to the MM0 verifier.
use super::*;
use crate::text::{clean_names, spells, read_application, read_leaf, read_close};
use crate::machine::formed;

verus! {

// A single local addition, embedded at bit 1 so bit 0 stays available
// for the fixed initial carry required by the existing cell theorem.
pub open spec fn local(j:int,b:int,p:int)->Word {
    Word{left:(2*(j/2%2)) as u64, right:(2*b) as u64, sub:false,
        value:(2*(p/2)) as u64,
        flags:Seq::new(65,|i:int| if i==1 {j%2} else if i==2 {p%2} else {0int})}
}

pub open spec fn add(t:Expected,j:int,b:int,p:int,tail:Seq<u8>)->Seq<u8> {
    call_text(t,113+4*(j/2%2)+2*b+j%2,args_text(t,local(j,b,p),1,0,tail))
}

proof fn read_add(t:Expected,d:Seq<Definition>,a:Seq<App>,r:usize,rest:Seq<usize>,
    j:int,b:int,p:int,tail:Seq<u8>)
    requires tables(d),clean_names(t.names@),t.names@.len()>=129,
        formed(a,t.names@.len() as int,0),a.len()<=usize::MAX,
        0<=j<16,0<=p<4,0<=b<2,r<a.len(),rest.len()>0,
        spells(a,t.names@,0,add(t,j,b,p,tail),seq![r]+rest),
    ensures spells(a,t.names@,0,tail,rest),
        expand(d,a,0,r as int)==Some(0usize) ==> (j/2%2)+b+j%2==p/2+2*(p%2),
{
    let w=local(j,b,p);
    reveal_with_fuel(high,2);
    assert(links(w));
    assert(outputs(w,1)==p);
    let id=113+4*(j/2%2)+2*b+j%2;
    assert(pair_id(inputs(w,1),false)==id);
    crate::conversion::formal_marker();
    read_application(a,t.names@,0,r,rest,id,args_text(t,w,1,0,tail));
    let args=a[r as int].args@;
    assert(args.len()==4);
    read_args(t,w,1,a,args,rest,0,tail,r as int);
    assert(cell(a,r as int,w,1));
    cell_iff(d,a,r as int,w,1);
}

spec fn selected(j:int)->int { if j/4==3 {1int} else {0int} }

pub open spec fn slot(t:Expected,j:int,p:int,tail:Seq<u8>)->Seq<u8> {
    call_text(t,5+j/4,add(t,j,0,p,add(t,j,1,p,seq![41u8,32u8]+tail)))
}

proof fn meet(t:Expected,d:Seq<Definition>,mmb:Seq<u8>,j:int)
    requires crate::reference::established(crate::GENESIS@),crate::text::canonical_text(t),
        crate::file::accepted(mmb,t),complete_library(t,d),tables(d),0<=j<16,
    ensures head(d,5+j/4)==Some(selected(j) as usize),d[2+j/4].vars==2,
{
    let x=(j/8) as u64;
    let y=(j/4%2) as u64;
    assert(x<=1 && y<=1);
    assert((x>>0usize)&1==x && (y>>0usize)&1==y
        && ((x&y)>>0usize)&1==(if x==1 && y==1 {1u64}else{0u64}))
        by(bit_vector) requires x<=1,y<=1;
    assert(logic_id(5,x,y,0)==5+j/4);
    logic_entry(t,mmb,d,5,x,y,0);
    assert(crate::file::definition_at(t,d,2+j/4));
}

proof fn read_slot(t:Expected,d:Seq<Definition>,mmb:Seq<u8>,a:Seq<App>,r:usize,rest:Seq<usize>,
    j:int,p:int,tail:Seq<u8>)
    requires crate::reference::established(crate::GENESIS@),crate::text::canonical_text(t),
        crate::file::accepted(mmb,t),complete_library(t,d),
        tables(d),clean_names(t.names@),t.names@.len()>=129,
        formed(a,t.names@.len() as int,0),a.len()<=usize::MAX,
        0<=j<16,0<=p<4,r<a.len(),rest.len()>0,expand(d,a,0,r as int)==Some(0usize),
        spells(a,t.names@,0,slot(t,j,p,tail),seq![r]+rest),
    ensures spells(a,t.names@,0,tail,rest),
        (j/2%2)+selected(j)+j%2==p/2+2*(p%2),
{
    meet(t,d,mmb,j);
    crate::conversion::formal_marker();
    let end=seq![41u8,32u8]+tail;
    let right=add(t,j,1,p,end);
    read_application(a,t.names@,0,r,rest,5+j/4,add(t,j,0,p,right));
    let xs=a[r as int].args@;
    assert(xs.len()==2);
    let done=seq![VAR]+rest;
    assert(ext_equal(seq![xs[0]]+(seq![xs[1]]+done),xs+seq![VAR]+rest));
    read_add(t,d,a,xs[0],seq![xs[1]]+done,j,0,p,right);
    read_add(t,d,a,xs[1],done,j,1,p,end);
    read_close(a,t.names@,0,rest,tail);
    let child=xs[selected(j)] as int;
    assert(child<r);
    assert(expand(d,a,0,r as int)==expand(d,a,0,child));
    if selected(j)==0 {assert(child==xs[0]);} else {assert(child==xs[1]);}
}

// -1 denotes an unused slot. Its only encoding is the literal ok.
pub open spec fn shape(s:Seq<int>)->bool {
    &&& s.len()==16
    &&& forall |j:int| 0<=j<16 ==> -1<= #[trigger] s[j]<4
}

pub open spec fn entries(t:Expected,s:Seq<int>,j:int)->Seq<u8>
    decreases 64-j,
{
    if j>=64 {seq![41u8]} else {
        let tail=entries(t,s,j+1);
        if j<16 && s[j]>=0 {slot(t,j,s[j],tail)}
        else {t.names@[0].0@+seq![32u8]+tail}
    }
}

spec fn correct(s:Seq<int>,j:int)->bool {
    s[j]<0 || j/2%2+selected(j)+j%2==s[j]/2+2*(s[j]%2)
}

proof fn scan(t:Expected,d:Seq<Definition>,mmb:Seq<u8>,a:Seq<App>,xs:Seq<usize>,
    s:Seq<int>,j:int)
    requires crate::reference::established(crate::GENESIS@),crate::text::canonical_text(t),
        crate::file::accepted(mmb,t),complete_library(t,d),
        tables(d),clean_names(t.names@),t.names@.len()>=129,
        formed(a,t.names@.len() as int,0),a.len()<=usize::MAX,
        shape(s),0<=j<=64,xs.len()+j==64,
        forall |p:int| 0<=p<xs.len() ==> #[trigger] xs[p]<a.len() && expand(d,a,0,xs[p] as int)==Some(0usize),
        spells(a,t.names@,0,entries(t,s,j),xs+seq![VAR]),
    ensures forall |p:int| j<=p<16 ==> #[trigger] correct(s,p),
    decreases 64-j,
{
    if j<64 {
        crate::conversion::formal_marker();
        let rest=xs.skip(1)+seq![VAR];
        let tail=entries(t,s,j+1);
        assert(ext_equal(seq![xs[0]]+rest,xs+seq![VAR]));
        if j<16 && s[j]>=0 {
            read_slot(t,d,mmb,a,xs[0],rest,j,s[j],tail);
        } else {
            read_leaf(a,t.names@,xs[0],rest,0,tail);
        }
        assert forall |p:int| 0<=p<xs.skip(1).len() implies
            #[trigger] xs.skip(1)[p]<a.len() && expand(d,a,0,xs.skip(1)[p] as int)==Some(0usize) by {
            assert(xs.skip(1)[p]==xs[p+1]);
        }
        scan(t,d,mmb,a,xs.skip(1),s,j+1);
        assert(j<16 ==> correct(s,j));
    }
}

proof fn same_entries(t:Expected,u:Expected,s:Seq<int>,j:int)
    requires same_names(t,u),t.names@.len()>=129,shape(s),0<=j<=64,
    ensures entries(t,s,j)==entries(u,s,j),
    decreases 64-j,
{
    if j<64 {
        same_entries(t,u,s,j+1);
        if j<16 && s[j]>=0 {
            let end=seq![41u8,32u8]+entries(u,s,j+1);
            same_args(t,u,local(j,1,s[j]),1,0,end);
            assert(t.names@[113+4*(j/2%2)+2+j%2].0@==u.names@[113+4*(j/2%2)+2+j%2].0@);
            assert(add(t,j,1,s[j],end)==add(u,j,1,s[j],end));
            same_args(t,u,local(j,0,s[j]),1,0,add(u,j,1,s[j],end));
            assert(t.names@[113+4*(j/2%2)+j%2].0@==u.names@[113+4*(j/2%2)+j%2].0@);
            assert(t.names@[5+j/4].0@==u.names@[5+j/4].0@);
        } else {
            assert(t.names@[0].0@==u.names@[0].0@);
        }
    }
}

pub open spec fn sound(t:Expected,k:int,s:Seq<int>)->bool {
    &&& shape(s) && 0<=k<t.rows@.len()
    &&& t.rows@[k].0@==call_text(t,2,entries(t,s,0))
}

proof fn from_sound(t:Expected,d:Seq<Definition>,mmb:Seq<u8>,u:Expected,k:int,s:Seq<int>)
    requires crate::reference::established(crate::GENESIS@),crate::text::canonical_text(t),
        crate::file::accepted(mmb,t),complete_library(t,d),
        tables(d),clean_names(t.names@),t.names@.len()>=129,
        crate::text::canonical_text(u),t.source.0@==u.source.0@,sound(u,k,s),
    ensures forall |j:int| 0<=j<16 ==> #[trigger] correct(s,j),
{
    crate::text::same_text(t,u);
    same_entries(t,u,s,0);
    assert(t.names@[2].0@==u.names@[2].0@);
    assert(sound(t,k,s));
    assert(crate::file::conclusion(t,d,k));
    let (a,h,e)=choose |a:Seq<App>,h:usize,e:usize| #[trigger] conclusion_at(t,d,k,a,h,e);
    crate::conversion::formal_marker();
    let xs=a[e as int].args@;
    assert(ext_equal(seq![e]+seq![],seq![e]));
    read_application(a,t.names@,0,e,seq![],2,entries(t,s,0));
    assert(ext_equal(xs+seq![VAR]+seq![],xs+seq![VAR]));
    scan(t,d,mmb,a,xs,s,0);
}

// Stage k consumes 64-k columns. Bit zero of the sum is emitted,
// and the remaining bits are the next stage's input.
pub struct Wiring {
    pub x:u64,
    pub y:u64,
    pub value:u64,
    pub subtotal:Seq<u64>,
    pub carry:Seq<Seq<int>>,
}

pub open spec fn index(w:Wiring,k:int,i:int)->int {
    8*digit(w.x as int,i)+4*digit(w.y as int,k)
        +2*digit(w.subtotal[k] as int,i)+w.carry[k][i]
}

pub open spec fn connection(w:Wiring,s:Seq<int>,k:int,i:int)->bool {
    let j=index(w,k,i);
    let p=s[j];
    &&& 0<=j<16 && 0<=p<4
    &&& p%2==w.carry[k][i+1]
    &&& p/2==if i==0 {digit(w.value as int,k)} else {digit(w.subtotal[k+1] as int,i-1)}
}

pub open spec fn connected(w:Wiring,s:Seq<int>)->bool {
    &&& w.subtotal.len()==65 && w.subtotal[0]==0 && w.carry.len()==64
    &&& forall |k:int| 0<=k<64 ==> (#[trigger] w.carry[k]).len()==65-k && w.carry[k][0]==0
    &&& forall |k:int,i:int| 0<=k<64 && 0<=i<64-k ==> #[trigger] connection(w,s,k,i)
    &&& forall |j:int| 0<=j<16 && #[trigger] s[j]>=0 ==> exists |k:int,i:int|
        0<=k<64 && 0<=i<64-k && #[trigger] index(w,k,i)==j
}

spec fn total(w:Wiring,k:int)->int {
    digit(w.value as int,k)+2*(w.subtotal[k+1] as int)
}

proof fn next_bits(w:Wiring,k:int,i:int)
    requires 0<=k<64,0<i<=64-k,w.subtotal.len()==65,
    ensures high(total(w,k),i)==high(w.subtotal[k+1] as int,i-1),
    decreases i,
{
    if i==1 {
        reveal_with_fuel(high,2);
        assert(total(w,k)/2==w.subtotal[k+1] as int);
    } else { next_bits(w,k,i-1); }
}

// After dropping i local columns, only the weighted last carry and
// the unchecked high bits of the subtotal may remain in this difference.
spec fn balance(w:Wiring,k:int,i:int)->int {
    high(w.subtotal[k] as int,i)+high(w.x as int,i)*digit(w.y as int,k)
        +w.carry[k][i]-high(total(w,k),i)
}

// Splitting at the low bit commutes with multiplication by a single bit.
proof fn split_product(j:int,u:int,v:int,x:int,next:int)
    requires 0<=u<2,0<=v<2,j/4==2*u+v,x==2*next+u,
    ensures x*v==2*(next*v)+selected(j),
{
    if v==0 {
        assert(selected(j)==0);
        assert(x*v==0 && next*v==0);
    } else {
        assert(v==1);
        assert(selected(j)==u);
        assert(x*v==x && next*v==next);
    }
}

proof fn column(w:Wiring,s:Seq<int>,k:int,i:int)
    requires connected(w,s),shape(s),0<=k<64,0<=i<64-k,
        forall |p:int| 0<=p<16 ==> #[trigger] correct(s,p),
    ensures balance(w,k,i)==2*balance(w,k,i+1),
{
    assert(connection(w,s,k,i));
    let j=index(w,k,i);
    let u=digit(w.x as int,i);
    let v=digit(w.y as int,k);
    let a=digit(w.subtotal[k] as int,i);
    let c=w.carry[k][i];
    if i>0 { assert(connection(w,s,k,i-1)); next_bits(w,k,i); }
    assert(0<=c<2);
    assert(j%2==c && j/2%2==a && j/4==2*u+v);
    assert(correct(s,j));
    assert(digit(total(w,k),i)==s[j]/2);
    assert(high(w.x as int,i)==2*high(w.x as int,i+1)+u);
    assert(high(w.subtotal[k] as int,i)==2*high(w.subtotal[k] as int,i+1)+a);
    assert(high(total(w,k),i)==2*high(total(w,k),i+1)+digit(total(w,k),i));
    assert(a+selected(j)+c==digit(total(w,k),i)+2*w.carry[k][i+1]);
    split_product(j,u,v,high(w.x as int,i),high(w.x as int,i+1));
}

proof fn carry_sum(w:Wiring,s:Seq<int>,k:int,i:int)
    requires connected(w,s),shape(s),0<=k<64,0<=i<=64-k,
        forall |p:int| 0<=p<16 ==> #[trigger] correct(s,p),
    ensures balance(w,k,i)==radix(64-k-i)*balance(w,k,64-k),
    decreases 64-k-i,
{
    if i<64-k {
        column(w,s,k,i);
        carry_sum(w,s,k,i+1);
        let q=balance(w,k,64-k);
        let r=radix(64-k-(i+1));
        assert(radix(64-k-i)==2*r);
        assert((2*r)*q==2*(r*q)) by(nonlinear_arith);
    }
}

// The difference between the remaining product and output is a
// multiple of 2^(64-k). Unused high bits cannot affect the result.
spec fn gap(w:Wiring,k:int)->int {
    w.subtotal[k] as int+(w.x as int)*high(w.y as int,k)-high(w.value as int,k)
}

proof fn step(w:Wiring,k:int)
    requires 0<=k<64,w.subtotal.len()==65,w.carry.len()==64,w.carry[k].len()>0,w.carry[k][0]==0,
    ensures gap(w,k)==balance(w,k,0)+2*gap(w,k+1),
{
    let x=w.x as int;
    let y=w.y as int;
    assert(high(y,k)==digit(y,k)+2*high(y,k+1));
    assert(x*high(y,k)==x*digit(y,k)+2*(x*high(y,k+1))) by(nonlinear_arith)
        requires high(y,k)==digit(y,k)+2*high(y,k+1);
    assert(high(w.value as int,k)==digit(w.value as int,k)+2*high(w.value as int,k+1));
}

proof fn chain(w:Wiring,s:Seq<int>,k:int)->(q:int)
    requires connected(w,s),shape(s),0<=k<=64,
        forall |p:int| 0<=p<16 ==> #[trigger] correct(s,p),
    ensures gap(w,k)==radix(64-k)*q,
    decreases 64-k,
{
    if k==64 {
        bound(w.value,64);
        bound(w.y,64);
        assert(radix(0)==1);
        assert(high(w.value as int,64)==0 && high(w.y as int,64)==0);
        assert(gap(w,64)==w.subtotal[64] as int);
        w.subtotal[64] as int
    } else {
        let a=chain(w,s,k+1);
        carry_sum(w,s,k,0);
        step(w,k);
        let b=balance(w,k,64-k);
        let r=radix(64-k-1);
        assert(radix(64-k)==2*r);
        assert((2*r)*(a+b)==2*(r*a)+(2*r)*b) by(nonlinear_arith);
        assert(gap(w,k+1)==r*a);
        assert(balance(w,k,0)==(2*r)*b);
        assert(gap(w,k)==radix(64-k)*(a+b));
        a+b
    }
}

proof fn product(s:Seq<int>,w:Wiring)
    requires shape(s),connected(w,s),forall |p:int| 0<=p<16 ==> #[trigger] correct(s,p),
    ensures w.value==((w.x as int)*(w.y as int))%18446744073709551616int,
{
    let q=chain(w,s,0);
    radix64();
    let xy=(w.x as int)*(w.y as int);
    let m=18446744073709551616int;
    assert(xy==m*q+w.value);
    assert((m*q+w.value)%m==w.value);
}

// The witness reports its own word. Do not assume it agrees with the
// diagonal extracted from the sound table.
pub open spec fn summand(w:Wiring,k:int)->int {
    4*digit(w.subtotal[k] as int,0)
        +2*(if digit(w.x as int,0)==1 && digit(w.y as int,k)==1 {1int} else {0int})
}

pub open spec fn bits(t:Expected,w:Wiring,z:u64,k:int)->Seq<u8>
    decreases 64-k,
{
    if k>=64 { seq![41u8] } else {
        call_text(t,89+summand(w,k),logic_args(t,digit(z as int,k),bits(t,w,z,k+1)))
    }
}

proof fn same_bits(t:Expected,u:Expected,w:Wiring,z:u64,k:int)
    requires same_names(t,u),t.names@.len()>=129,w.subtotal.len()==65,0<=k<=64,
    ensures bits(t,w,z,k)==bits(u,w,z,k),
    decreases 64-k,
{
    if k<64 {
        same_bits(t,u,w,z,k+1);
        let h=89+summand(w,k);
        let p=digit(z as int,k);
        assert(t.names@[h].0@==u.names@[h].0@);
        assert(t.names@[p].0@==u.names@[p].0@);
        assert(t.names@[1-p].0@==u.names@[1-p].0@);
    }
}

proof fn read_sum(t:Expected,d:Seq<Definition>,a:Seq<App>,j:usize,rest:Seq<usize>,
    k:int,p:int,tail:Seq<u8>)
    requires tables(d),clean_names(t.names@),t.names@.len()>=129,
        formed(a,t.names@.len() as int,0),a.len()<=usize::MAX,
        0<=k<8,0<=p<2,j<a.len(),rest.len()>0,expand(d,a,0,j as int)==Some(0usize),
        spells(a,t.names@,0,call_text(t,89+k,logic_args(t,p,tail)),seq![j]+rest),
    ensures spells(a,t.names@,0,tail,rest),p==sum_wire(k),
{
    crate::conversion::formal_marker();
    read_application(a,t.names@,0,j,rest,89+k,logic_args(t,p,tail));
    let xs=a[j as int].args@;
    assert(xs.len()==2);
    logic_leaves(t,p,a,j,rest,tail);
    let q=sum_wire(k);
    assert(column_defs(d,k,false));
    bit_head(d,89+k,q);
    let child=xs[q] as int;
    assert(child<j);
    assert(expand(d,a,0,j as int)==expand(d,a,0,child));
    if p!=q {
        assert(leaf(a,child,1));
        assert(expand(d,a,0,child)==Some(1usize));
    }
}

proof fn diagonal(w:Wiring,s:Seq<int>,k:int)
    requires connected(w,s),shape(s),0<=k<64,
        forall |p:int| 0<=p<16 ==> #[trigger] correct(s,p),
    ensures digit(w.value as int,k)==sum_wire(summand(w,k)),
{
    let j=index(w,k,0);
    assert(connection(w,s,k,0));
    assert(correct(s,j));
    let u=digit(w.x as int,0);
    let v=digit(w.y as int,k);
    let a=digit(w.subtotal[k] as int,0);
    assert(j/2%2==a && j/4==2*u+v && j%2==0);
    assert(summand(w,k)==4*a+2*selected(j));
    column_identity(a,selected(j),0,false);
}

proof fn witness_scan(t:Expected,d:Seq<Definition>,a:Seq<App>,xs:Seq<usize>,
    s:Seq<int>,w:Wiring,z:u64,k:int)
    requires tables(d),clean_names(t.names@),t.names@.len()>=129,
        formed(a,t.names@.len() as int,0),a.len()<=usize::MAX,
        shape(s),connected(w,s),0<=k<=64,xs.len()+k==64,
        forall |p:int| 0<=p<16 ==> #[trigger] correct(s,p),
        forall |p:int| 0<=p<xs.len() ==> #[trigger] xs[p]<a.len() && expand(d,a,0,xs[p] as int)==Some(0usize),
        spells(a,t.names@,0,bits(t,w,z,k),xs+seq![VAR]),
    ensures high(z as int,k)==high(w.value as int,k),
    decreases 64-k,
{
    if k==64 {
        bound(z,k);
        bound(w.value,k);
    } else {
        let rest=xs.skip(1)+seq![VAR];
        let tail=bits(t,w,z,k+1);
        assert(ext_equal(seq![xs[0]]+rest,xs+seq![VAR]));
        read_sum(t,d,a,xs[0],rest,summand(w,k),digit(z as int,k),tail);
        diagonal(w,s,k);
        assert forall |p:int| 0<=p<xs.skip(1).len() implies
            #[trigger] xs.skip(1)[p]<a.len() && expand(d,a,0,xs.skip(1)[p] as int)==Some(0usize) by {
            assert(xs.skip(1)[p]==xs[p+1]);
        }
        witness_scan(t,d,a,xs.skip(1),s,w,z,k+1);
    }
}

pub open spec fn pair(u:Expected,row:int,s:Seq<int>,w:Wiring,z:u64)->bool {
    &&& 0<=row && sound(u,2*row+1,s) && connected(w,s)
    &&& u.rows@[2*row].0@==call_text(u,2,bits(u,w,z,0))
}

pub proof fn from_pair(target:Seq<u8>,mmb:Seq<u8>,n:usize,u:Expected,row:int,s:Seq<int>,w:Wiring,z:u64)
    requires crate::checked(target,mmb,n),u.source.0@==target,
        crate::reference::established(crate::GENESIS@),
        crate::text::canonical_text(u),pair(u,row,s,w,z),
    ensures n==u.rows@.len(),z==w.value,z==((w.x as int)*(w.y as int))%18446744073709551616int,
{
    let k=2*row;
    let t=choose |t:Expected| t.source.0@==target && t.rows@.len()==n
        && #[trigger] crate::file::accepted(mmb,t) && crate::file::expanded(t)
        && crate::pairing(t.labels@)==Some(None)
        && crate::text::fixed(t) && crate::text::unique_names(t.names@) && crate::text::unique_names(t.labels@);
    crate::file::accepted_source(mmb,t);
    crate::text::checked_layout(t);
    crate::text::same_text(t,u);
    crate::text::names_clean(t);
    crate::text::primitive_names(t);
    let reference=choose |v:Expected| crate::text::canonical_text(v) && #[trigger] table_sources(v)
        && crate::reference::spelling(v);
    same_tables(t,reference);
    crate::file::inspect_expansion(t);
    let d=choose |d:Seq<Definition>| #[trigger] complete_library(t,d);
    tables_from_text(t,d);
    from_sound(t,d,mmb,u,k+1,s);
    product(s,w);
    same_bits(t,u,w,z,0);
    assert(t.names@[2].0@==u.names@[2].0@);
    assert(t.rows@[k].0@==call_text(t,2,bits(t,w,z,0)));
    assert(crate::file::conclusion(t,d,k));
    let (a,h,e)=choose |a:Seq<App>,h:usize,e:usize| #[trigger] conclusion_at(t,d,k,a,h,e);
    crate::conversion::formal_marker();
    let xs=a[e as int].args@;
    assert(ext_equal(seq![e]+seq![],seq![e]));
    read_application(a,t.names@,0,e,seq![],2,bits(t,w,z,0));
    assert(ext_equal(xs+seq![VAR]+seq![],xs+seq![VAR]));
    witness_scan(t,d,a,xs,s,w,z,0);
}

}
