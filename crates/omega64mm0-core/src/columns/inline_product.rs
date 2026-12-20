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
        assert((w.x as int)*high(w.y as int,64)==0) by(nonlinear_arith)
            requires high(w.y as int,64)==0;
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
    ensures high(z as int,k)==high(w.value as int,k),high(z as int,k)==division::read_output(d,a,xs),
    decreases 64-k,
{
    if k==64 {
        bound(z,k);
        bound(w.value,k);
    } else {
        let rest=xs.skip(1)+seq![VAR];
        let tail=bits(t,w,z,k+1);
        assert(ext_equal(seq![xs[0]]+rest,xs+seq![VAR]));
        division::read_bit(t,d,a,xs[0],rest,false,summand(w,k),digit(z as int,k),tail);
        diagonal(w,s,k);
        assert forall |p:int| 0<=p<xs.skip(1).len() implies
            #[trigger] xs.skip(1)[p]<a.len() && expand(d,a,0,xs.skip(1)[p] as int)==Some(0usize) by {
            assert(xs.skip(1)[p]==xs[p+1]);
        }
        witness_scan(t,d,a,xs.skip(1),s,w,z,k+1);
        assert(high(z as int,k)==digit(z as int,k)+2*high(z as int,k+1));
    }
}

pub open spec fn pair(u:Expected,row:int,s:Seq<int>,w:Wiring,z:u64)->bool {
    &&& 0<=row && sound(u,2*row+1,s) && connected(w,s)
    &&& u.rows@[2*row].0@==call_text(u,2,bits(u,w,z,0))
}


pub open spec fn prior(x:u64,y:u64,k:int)->u64
    decreases k,
{
    if k<=0 {0u64} else {
        let v=if digit(y as int,k-1)==0 {0u64} else {x};
        (canonical(prior(x,y,k-1),v,false).value/2) as u64
    }
}

pub open spec fn stage_word(x:u64,y:u64,k:int)->Word {
    canonical(prior(x,y,k),if digit(y as int,k)==0 {0u64} else {x},false)
}

pub open spec fn assembled(x:u64,y:u64,k:int)->int
    decreases 64-k,
{
    if k>=64 {0int} else {
        digit(stage_word(x,y,k).value as int,0)+2*assembled(x,y,k+1)
    }
}

pub open spec fn build(x:u64,y:u64)->Wiring {
    Wiring{x,y,value:assembled(x,y,0) as u64,
        subtotal:Seq::new(65,|k:int|prior(x,y,k)),
        carry:Seq::new(64,|k:int|stage_word(x,y,k).flags.take(65-k))}
}

pub open spec fn visited(w:Wiring,j:int)->bool {
    exists |k:int,i:int| 0<=k<64 && 0<=i<64-k && #[trigger] index(w,k,i)==j
}

pub open spec fn response(j:int)->int {
    let h=4*(j/2%2)+2*(if j/4==3 {1int} else {0int})+j%2;
    2*sum_wire(h)+flag_wire(h,false)
}

pub open spec fn table(w:Wiring)->Seq<int> {
    Seq::new(16,|j:int|if visited(w,j) {response(j)} else {-1int})
}

proof fn range(x:u64,y:u64,k:int)
    requires 0<=k<=64,
    ensures 0<=assembled(x,y,k)<radix(64-k),
    decreases 64-k,
{
    if k<64 {range(x,y,k+1);}
}

proof fn split_bit(t:int,b:int,n:int)
    requires 0<=b<2,t==b+2*n,
    ensures t/2==n,t%2==b,
{}

proof fn assembled_bit(x:u64,y:u64,k:int)
    requires 0<=k<64,
    ensures high(build(x,y).value as int,k)==assembled(x,y,k),
        digit(build(x,y).value as int,k)==digit(stage_word(x,y,k).value as int,0),
    decreases k,
{
    if k==0 {range(x,y,0);radix64();}
    else {
        assembled_bit(x,y,k-1);
        split_bit(assembled(x,y,k-1),digit(stage_word(x,y,k-1).value as int,0),assembled(x,y,k));
    }
    split_bit(assembled(x,y,k),digit(stage_word(x,y,k).value as int,0),assembled(x,y,k+1));
}

proof fn shift(v:u64,i:int)
    requires 0<i<64,
    ensures high(v as int,i)==high((v/2) as int,i-1),
    decreases i,
{
    if i==1 {reveal_with_fuel(high,2);}
    else {shift(v,i-1);}
}

proof fn single_cell(a:Word,x:u64,v:int,i:int,j:int)
    requires 0<=i<64,0<=v<2,
        a==canonical(a.left,if v==0 {0u64} else {x},false),
        j==8*digit(x as int,i)+4*v+2*digit(a.left as int,i)+a.flags[i],
    ensures 0<=j<16,0<=response(j)<4,
        response(j)%2==a.flags[i+1],response(j)/2==digit(a.value as int,i),
{
    all_inputs(a.left,a.right,false);
    assert(a==canonical(a.left,a.right,false));
    assert(encoded(a,i));
    assert(0<=a.flags[i]<2);
    assert(j/4==2*digit(x as int,i)+v && j/2%2==digit(a.left as int,i) && j%2==a.flags[i]);
    if v==0 {zero_high(i);}
    assert(selected(j)==digit(a.right as int,i));
    assert(response(j)==2*sum_wire(inputs(a,i))+flag_wire(inputs(a,i),false));
}

proof fn slot_at(x:u64,y:u64,k:int,i:int)
    requires 0<=k<64,0<=i<64-k,
    ensures ({
        let w=build(x,y);
        let j=index(w,k,i);
        &&& 0<=j<16 && 0<=table(w)[j]<4
        &&& table(w)[j]%2==w.carry[k][i+1]
        &&& table(w)[j]/2==digit(stage_word(x,y,k).value as int,i)
    }),
{
    let w=build(x,y);
    let a=stage_word(x,y,k);
    let v=digit(y as int,k);
    let j=index(w,k,i);
    assert(w.carry[k][i]==a.flags[i] && w.carry[k][i+1]==a.flags[i+1]);
    single_cell(a,x,v,i,j);
    assert(visited(w,j));
}

proof fn input_column(x:u64,y:u64,k:int,i:int)
    requires 0<=k<64,0<=i<64-k,
    ensures connection(build(x,y),table(build(x,y)),k,i),
{
    let w=build(x,y);
    let a=stage_word(x,y,k);
    slot_at(x,y,k,i);
    if i==0 {assembled_bit(x,y,k);}
    else {
        assert(prior(x,y,k+1)==a.value/2);
        shift(a.value,i);
    }
}

proof fn zero_high(i:int)
    requires 0<=i<=64,
    ensures high(0,i)==0,
    decreases i,
{
    if i>0 {zero_high(i-1);}
}

proof fn response_equation(j:int)
    requires 0<=j<16,
    ensures 0<=response(j)<4,
        j/2%2+selected(j)+j%2==response(j)/2+2*(response(j)%2),
{
    column_identity(j/2%2,selected(j),j%2,false);
}

proof fn make_board(x:u64,y:u64)
    ensures ({
        let w=build(x,y);
        let s=table(w);
        &&& connected(w,s) && shape(s)
        &&& forall |j:int| 0<=j<16 ==> #[trigger] correct(s,j)
    }),
{
    let w=build(x,y);
    let s=table(w);
    assert forall |j:int| 0<=j<16 implies #[trigger] correct(s,j) && -1<=s[j]<4 by {
        response_equation(j);
    }
    assert forall |j:int| 0<=j<16 && #[trigger] s[j]>=0 implies visited(w,j) by {}
    assert forall |k:int| 0<=k<64 implies (#[trigger] w.carry[k]).len()==65-k
        && w.carry[k][0]==0 by {
        let a=stage_word(x,y,k);
        all_inputs(a.left,a.right,false);
        assert(a==canonical(a.left,a.right,false));
    }
    assert forall |k:int,i:int| 0<=k<64 && 0<=i<64-k implies #[trigger] connection(w,s,k,i) by {
        input_column(x,y,k,i);
    }
}

pub proof fn construct_path(x:u64,y:u64)
    ensures ({
        let w=build(x,y);
        &&& connected(w,table(w)) && shape(table(w))
        &&& w.value==(x as int)*(y as int)%18446744073709551616int
    }),
{
    make_board(x,y);
    let w=build(x,y);
    product(table(w),w);
}


spec fn valid(w:Wiring,s:Seq<int>)->bool {
    &&& connected(w,s) && shape(s)
    &&& forall |j:int| 0<=j<16 ==> #[trigger] correct(s,j)
}

proof fn uniquely_selected(s:Seq<int>,j:int)
    requires shape(s),0<=j<16,correct(s,j),s[j]>=0,
    ensures s[j]==response(j),
{
    response_equation(j);
}

proof fn no_carry(w:Wiring,s:Seq<int>,k:int,i:int)
    requires valid(w,s),0<=k<64,0<=i<=64-k,digit(w.y as int,k)==0,
    ensures w.carry[k][i]==0,
    decreases i,
{
    if i>0 {
        no_carry(w,s,k,i-1);
        assert(connection(w,s,k,i-1));
        let j=index(w,k,i-1);
        assert(correct(s,j) && selected(j)==0 && j%2==0);
    } else {assert(w.carry[k][0]==0);}
}

proof fn unused(w:Wiring,s:Seq<int>,j:int)
    requires valid(w,s),j==1 || j==3 || j==9 || j==11,
    ensures s[j]== -1,
{
    if s[j]>=0 {
        let (k,i)=choose |k:int,i:int| 0<=k<64 && 0<=i<64-k && #[trigger] index(w,k,i)==j;
        if i>0 {assert(connection(w,s,k,i-1));} else {assert(w.carry[k][0]==0);}
        assert(0<=w.carry[k][i]<2);
        assert(digit(w.y as int,k)==0);
        no_carry(w,s,k,i);
    }
}

// Only columns below 64-k of subtotal[k] are read. Higher bits are
// deliberately unspecified, including the entire final subtotal.
pub open spec fn active(w:Wiring,b:Wiring)->bool {
    &&& w.x==b.x && w.y==b.y && w.value==b.value && w.carry==b.carry
    &&& w.subtotal.len()==65 && b.subtotal.len()==65
    &&& forall |k:int,i:int| 0<=k<64 && 0<=i<64-k ==>
        #[trigger] digit(w.subtotal[k] as int,i)==digit(b.subtotal[k] as int,i)
            && index(w,k,i)==index(b,k,i)
}

proof fn equal_cell(w:Wiring,s:Seq<int>,b:Wiring,t:Seq<int>,k:int,i:int)
    requires valid(w,s),valid(b,t),w.x==b.x,w.y==b.y,0<=k<64,0<=i<64-k,
        digit(w.subtotal[k] as int,i)==digit(b.subtotal[k] as int,i),
        w.carry[k][i]==b.carry[k][i],
    ensures index(w,k,i)==index(b,k,i),w.carry[k][i+1]==b.carry[k][i+1],
        i>0 ==> digit(w.subtotal[k+1] as int,i-1)==digit(b.subtotal[k+1] as int,i-1),
{
    assert(connection(w,s,k,i) && connection(b,t,k,i));
    uniquely_selected(s,index(w,k,i));
    uniquely_selected(t,index(b,k,i));
}

proof fn same_carry(w:Wiring,s:Seq<int>,b:Wiring,t:Seq<int>,k:int,i:int)
    requires valid(w,s),valid(b,t),w.x==b.x,w.y==b.y,0<=k<64,0<=i<=64-k,
        forall |j:int| 0<=j<64-k ==> #[trigger] digit(w.subtotal[k] as int,j)==digit(b.subtotal[k] as int,j),
    ensures w.carry[k][i]==b.carry[k][i],
    decreases i,
{
    if i>0 {
        same_carry(w,s,b,t,k,i-1);
        equal_cell(w,s,b,t,k,i-1);
    }
}

proof fn same_stage(w:Wiring,s:Seq<int>,b:Wiring,t:Seq<int>,k:int)
    requires valid(w,s),valid(b,t),w.x==b.x,w.y==b.y,0<=k<64,
    ensures w.carry[k]==b.carry[k],
        forall |j:int| 0<=j<64-k ==> #[trigger] digit(w.subtotal[k] as int,j)==digit(b.subtotal[k] as int,j),
    decreases k,
{
    if k>0 {
        same_stage(w,s,b,t,k-1);
        assert forall |j:int| 0<=j<64-k implies
            #[trigger] digit(w.subtotal[k] as int,j)==digit(b.subtotal[k] as int,j) by {
            equal_cell(w,s,b,t,k-1,j+1);
        }
    }
    assert forall |i:int| 0<=i<=64-k implies #[trigger] w.carry[k][i]==b.carry[k][i] by {
        same_carry(w,s,b,t,k,i);
    }
    assert(ext_equal(w.carry[k],b.carry[k]));
}

proof fn exact_slot(w:Wiring,s:Seq<int>,b:Wiring,j:int)
    requires valid(w,s),active(w,b),0<=j<16,
    ensures s[j]==table(b)[j],
{
    if s[j]>=0 {
        let (k,i)=choose |k:int,i:int| 0<=k<64 && 0<=i<64-k && #[trigger] index(w,k,i)==j;
        assert(index(b,k,i)==j);
        assert(visited(b,j));
        uniquely_selected(s,j);
    } else if visited(b,j) {
        let (k,i)=choose |k:int,i:int| 0<=k<64 && 0<=i<64-k && #[trigger] index(b,k,i)==j;
        assert(connection(w,s,k,i));
        assert(index(w,k,i)==j);
    }
}

proof fn recover(w:Wiring,s:Seq<int>)
    requires valid(w,s),
    ensures active(w,build(w.x,w.y)),s==table(build(w.x,w.y)),
        s[1]== -1 && s[3]== -1 && s[9]== -1 && s[11]== -1,
{
    let b=build(w.x,w.y);
    let t=table(b);
    make_board(w.x,w.y);
    product(s,w);
    product(t,b);
    assert forall |k:int| 0<=k<64 implies #[trigger] w.carry[k]==b.carry[k] by {
        same_stage(w,s,b,t,k);
    }
    assert(ext_equal(w.carry,b.carry));
    assert forall |k:int,i:int| 0<=k<64 && 0<=i<64-k implies
        #[trigger] digit(w.subtotal[k] as int,i)==digit(b.subtotal[k] as int,i)
            && index(w,k,i)==index(b,k,i) by {
        same_stage(w,s,b,t,k);
    }
    assert forall |j:int| 0<=j<16 implies #[trigger] s[j]==t[j] by {exact_slot(w,s,b,j);}
    assert(ext_equal(s,t));
    unused(w,s,1);
    unused(w,s,3);
    unused(w,s,9);
    unused(w,s,11);
}


proof fn witness_text(t:Expected,w:Wiring,b:Wiring,z:u64,k:int)
    requires active(w,b),0<=k<=64,
    ensures bits(t,w,z,k)==bits(t,b,z,k),
    decreases 64-k,
{
    if k<64 {
        witness_text(t,w,b,z,k+1);
        assert(digit(w.subtotal[k] as int,0)==digit(b.subtotal[k] as int,0));
        assert(summand(w,k)==summand(b,k));
    }
}

pub open spec fn bodies(t:Expected,i:int,x:u64,y:u64)->bool {
    let w=build(x,y);
    &&& 0<=i && 2*i+1<t.rows@.len()
    &&& t.rows@[2*i].0@==call_text(t,2,bits(t,w,w.value,0))
    &&& t.rows@[2*i+1].0@==call_text(t,2,entries(t,table(w),0))
}

pub proof fn characterize(t:Expected,m:Seq<u8>,n:usize,i:int,x:u64,y:u64)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,n),crate::text::canonical_text(t),
    ensures bodies(t,i,x,y) <==> (exists |w:Wiring,s:Seq<int>,r:u64|
        w.x==x && w.y==y && #[trigger] pair(t,i,s,w,r)),
        bodies(t,i,x,y) ==> ({
            let w=build(x,y);
            pair(t,i,table(w),w,w.value)
        }),
{
    if bodies(t,i,x,y) {
        construct_path(x,y);
        let w=build(x,y);
        assert(pair(t,i,table(w),w,w.value));
    }
    if exists |w:Wiring,s:Seq<int>,r:u64| w.x==x && w.y==y && #[trigger] pair(t,i,s,w,r) {
        let (w,s,r)=choose |w:Wiring,s:Seq<int>,r:u64| w.x==x && w.y==y && #[trigger] pair(t,i,s,w,r);
        from_pair(t.source.0@,m,n,t,i,s,w,r);
    }
}

pub proof fn from_pair(target:Seq<u8>,mmb:Seq<u8>,n:usize,u:Expected,row:int,s:Seq<int>,w:Wiring,z:u64)
    requires crate::checked(target,mmb,n),u.source.0@==target,
        crate::reference::established(crate::GENESIS@),
        crate::text::canonical_text(u),pair(u,row,s,w,z),
    ensures n==u.rows@.len(),z==w.value,z==((w.x as int)*(w.y as int))%18446744073709551616int,
        z==division::checked_output(target,mmb,n,row),
        active(w,build(w.x,w.y)),s==table(build(w.x,w.y)),bodies(u,row,w.x,w.y),
        s[1]== -1 && s[3]== -1 && s[9]== -1 && s[11]== -1,
{
    let k=2*row;
    let t=division::checked_layout(target,mmb,n);
    crate::file::accepted_source(mmb,t);
    crate::text::checked_layout(t);
    crate::text::same_text(t,u);
    crate::text::names_clean(t);
    crate::text::primitive_names(t);
    let reference=choose |v:Expected| crate::text::canonical_text(v) && #[trigger] table_sources(v)
        && crate::reference::spelling(v);
    same_tables(t,reference);
    crate::file::inspect_expansion(t);
    let d=division::definitions(t);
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
    division::output_at(target,mmb,n,row);
    recover(w,s);
    witness_text(u,w,build(w.x,w.y),z,0);
}

// Reconstruct one combined selector from the two actual definition heads.
// j packs the multiplicand bit, multiplier bit, subtotal bit and carry.
pub open spec fn selected_add(d:Seq<Definition>,j:int)->int {
    let bit=division::construct::read_slot(d,5+j/4);
    division::construct::read_slot(d,113+4*(j/2%2)+2*bit+j%2)
}

pub open spec fn replay_table(d:Seq<Definition>,w:Wiring)->Seq<int> {
    Seq::new(16,|j:int|if visited(w,j) {selected_add(d,j)} else {-1int})
}

proof fn replay_entries(t:Expected,d:Seq<Definition>,w:Wiring)
    requires fixed_library(t,d),
    ensures replay_table(d,w)==table(w),
{
    let s=replay_table(d,w);
    assert forall |j:int| 0<=j<16 implies #[trigger] s[j]==table(w)[j] by {
        if visited(w,j) {
            let b=if j/4==3 {1int} else {0int};
            let h=4*(j/2%2)+2*b+j%2;
            assert(head(d,5+j/4)==Some(expected_slot(5+j/4) as usize));
            assert(expected_slot(5+j/4)==b);
            assert(head(d,113+h)==Some(expected_slot(113+h) as usize));
            assert(expected_slot(113+h)==response(j));
        }
    }
    assert(ext_equal(s,table(w)));
}

pub open spec fn replay_stage(d:Seq<Definition>,x:u64,y:u64,k:int)->Word
    decreases k,
{
    let a=if k<=0 {0u64} else {(replay_stage(d,x,y,k-1).value/2) as u64};
    let b=if digit(y as int,k)==0 {0u64} else {x};
    division::construct::replay_word(d,a,b,false)
}

proof fn stage_matches(t:Expected,d:Seq<Definition>,x:u64,y:u64,k:int)
    requires fixed_library(t,d),0<=k<64,
    ensures replay_stage(d,x,y,k)==stage_word(x,y,k),
    decreases k,
{
    if k>0 {stage_matches(t,d,x,y,k-1);}
    division::construct::replay_columns(t,d,prior(x,y,k),if digit(y as int,k)==0 {0u64} else {x},false);
}

pub open spec fn replay_value(d:Seq<Definition>,x:u64,y:u64,k:int)->int
    decreases 64-k,
{
    if k>=64 {0int} else {
        digit(replay_stage(d,x,y,k).value as int,0)+2*replay_value(d,x,y,k+1)
    }
}

proof fn replay_suffix(t:Expected,d:Seq<Definition>,x:u64,y:u64,k:int)
    requires fixed_library(t,d),0<=k<=64,
    ensures replay_value(d,x,y,k)==assembled(x,y,k),
    decreases 64-k,
{
    if k<64 {
        stage_matches(t,d,x,y,k);
        replay_suffix(t,d,x,y,k+1);
    }
}

pub open spec fn replay(d:Seq<Definition>,x:u64,y:u64)->Wiring {
    Wiring{x,y,value:replay_value(d,x,y,0) as u64,
        subtotal:Seq::new(65,|k:int|if k==0 {0u64} else {(replay_stage(d,x,y,k-1).value/2) as u64}),
        carry:Seq::new(64,|k:int|replay_stage(d,x,y,k).flags.take(65-k))}
}

proof fn replay_matches(t:Expected,d:Seq<Definition>,x:u64,y:u64)
    requires fixed_library(t,d),
    ensures replay(d,x,y)==build(x,y),
{
    let a=replay(d,x,y);
    let b=build(x,y);
    replay_suffix(t,d,x,y,0);
    assert forall |k:int| 0<=k<=64 implies #[trigger] a.subtotal[k]==b.subtotal[k] by {
        if k>0 {stage_matches(t,d,x,y,k-1);}
    }
    assert forall |k:int| 0<=k<64 implies #[trigger] a.carry[k]==b.carry[k] by {
        stage_matches(t,d,x,y,k);
    }
    assert(ext_equal(a.subtotal,b.subtotal));
    assert(ext_equal(a.carry,b.carry));
}

// Three expression nodes per product slot. Both additions use the same
// candidate output. Only the branch selected by the actual AND has to
// expand to ok. Unused slots and all padding columns point to literal 0.
spec fn branch(j:int,b:int)->int { 113+4*(j/2%2)+2*b+j%2 }

spec fn placed_add(c:App,j:int,b:int,p:int)->bool {
    &&& c.id==branch(j,b)
    &&& c.args@.len()==4
    &&& forall |k:int| 0<=k<4 ==> #[trigger] c.args@[k]==if k==p {0usize} else {1usize}
}

spec fn triple(a:Seq<App>,j:int)->bool {
    let i=2+3*j;
    &&& placed_add(a[i],j,0,response(j))
    &&& placed_add(a[i+1],j,1,response(j))
    &&& binary(a,i+2,5+j/4,i,i+1)
}

spec fn target(s:Seq<int>,j:int)->int {
    if j<16 && s[j]>=0 {4+3*j} else {0int}
}

spec fn nested(a:Seq<App>,s:Seq<int>)->bool {
    &&& a.len()==68 && leaf(a,0,0) && leaf(a,1,1)
    &&& forall |j:int| 0<=j<16 ==> #[trigger] triple(a,j)
    &&& forall |i:int| 50<=i<66 ==> #[trigger] leaf(a,i,0)
    &&& a[66].id==2 && a[67].id==2
    &&& a[66].args@.len()==64 && a[67].args@.len()==64
    &&& forall |j:int| 0<=j<64 ==> #[trigger] a[66].args@[j]==0
    &&& forall |j:int| 0<=j<64 ==> #[trigger] a[67].args@[j]==target(s,j)
}

fn addition(j:usize,b:usize,p:usize)->(c:App)
    requires j<16,b<2,p<4,
    ensures placed_add(c,j as int,b as int,p as int),
{
    let mut args=alloc::vec::Vec::new();
    while args.len()<4
        invariant args.len()<=4,forall |k:int| 0<=k<args.len() ==>
            #[trigger] args@[k]==if k==p {0usize} else {1usize},
        decreases 4-args.len(),
    {
        let lit=if args.len()==p {0usize} else {1usize};
        args.push(lit);
    }
    App{id:113+4*(j/2%2)+2*b+j%2,args}
}

fn nested_board(p:&alloc::vec::Vec<usize>,used:&[bool;16],
    Ghost(d):Ghost<Seq<Definition>>,Ghost(s):Ghost<Seq<int>>)->(a:alloc::vec::Vec<App>)
    requires projections(d,p@),shape(s),
        forall |j:int| 0<=j<16 ==> (#[trigger] used@[j])==(s[j]>=0),
        forall |j:int| 0<=j<16 ==> head(d,5+j/4)==Some(#[trigger] selected(j) as usize)
            && head(d,branch(j,selected(j)))==Some(response(j) as usize)
            && (s[j]>=0 ==> s[j]==response(j)),
    ensures nested(a@,s),
{
    use alloc::vec::Vec;
    let mut a=Vec::new();
    a.push(App{id:0,args:Vec::new()});
    a.push(App{id:1,args:Vec::new()});
    let mut hyp=Vec::new();
    let mut end=Vec::new();
    let mut j=0usize;
    while j<64
        invariant j<=64,hyp.len()==j,end.len()==j,
            a.len()==if j<=16 {2+3*j} else if j<32 {34+j} else {66int},
            leaf(a@,0,0),leaf(a@,1,1),projections(d,p@),shape(s),
            forall |k:int| 0<=k<16 ==> (#[trigger] used@[k])==(s[k]>=0),
            forall |k:int| 0<=k<16 ==> head(d,5+k/4)==Some(#[trigger] selected(k) as usize)
                && head(d,branch(k,selected(k)))==Some(response(k) as usize)
                && (s[k]>=0 ==> s[k]==response(k)),
            forall |k:int| 0<=k<j && k<16 ==> #[trigger] triple(a@,k),
            forall |i:int| 50<=i<a.len() ==> #[trigger] leaf(a@,i,0),
            forall |k:int| 0<=k<j ==> #[trigger] hyp@[k]==0,
            forall |k:int| 0<=k<j ==> #[trigger] end@[k]==target(s,k),
        decreases 64-j,
    {
        let ghost prev=a@;
        let mut root=0usize;
        if j<16 {
            let h=5+j/4;
            let b=p[h];
            assert(head(d,h as int)==Some(selected(j as int) as usize));
            assert(b==selected(j as int));
            let id=113+4*(j/2%2)+2*b+j%2;
            assert(head(d,id as int)==Some(p@[id as int]));
            let pos=p[id];
            proof {response_equation(j as int);}
            assert(pos==response(j as int));
            let left=addition(j,0,pos);
            let right=addition(j,1,pos);
            let mut args=Vec::new();
            args.push(2+3*j);
            args.push(3+3*j);
            a.push(left);
            a.push(right);
            a.push(App{id:h,args});
            if used[j] {root=4+3*j;}
            assert(triple(a@,j as int));
        } else if j<32 {
            a.push(App{id:0,args:Vec::new()});
        }
        let ghost old_end=end@;
        assert(root==target(s,j as int));
        hyp.push(0usize);
        end.push(root);
        assert forall |k:int| 0<=k<j+1 implies #[trigger] end@[k]==target(s,k) by {
            if k<j {assert(old_end[k]==target(s,k));}
        }
        assert forall |k:int| 0<=k<j+1 && k<16 implies #[trigger] triple(a@,k) by {
            if k<j {assert(triple(prev,k));}
        }
        assert forall |i:int| 50<=i<a.len() implies #[trigger] leaf(a@,i,0) by {
            if i<prev.len() {assert(leaf(prev,i,0));}
        }
        j+=1;
    }
    assert(a.len()==66 && hyp.len()==64 && end.len()==64);
    let ghost prev=a@;
    a.push(App{id:2,args:hyp});
    a.push(App{id:2,args:end});
    assert forall |k:int| 0<=k<16 implies #[trigger] triple(a@,k) by {assert(triple(prev,k));}
    assert forall |i:int| 50<=i<66 implies #[trigger] leaf(a@,i,0) by {assert(leaf(prev,i,0));}
    assert forall |k:int| 0<=k<64 implies #[trigger] a@[67].args@[k]==target(s,k) by {
        assert(end@[k]==target(s,k));
    }
    a
}

proof fn nested_shape(a:Seq<App>,s:Seq<int>)
    requires nested(a,s),
    ensures formed(a,129,0),
{
    assert forall |i:int| 0<=i<a.len() implies ({
        let x=#[trigger] a[i];
        &&& x.id<129 && x.args@.len()==crate::machine::arity(x.id)
        &&& forall |k:int| 0<=k<x.args@.len() ==> ({
            let p=#[trigger] x.args@[k];
            p<i && a[p as int].id!=2
        })
    }) by {
        let x=a[i];
        if 2<=i<50 {
            let j=(i-2)/3;
            let b=(i-2)%3;
            assert(triple(a,j));
            if b<2 {
                assert(placed_add(x,j,b,response(j)));
                assert forall |k:int| 0<=k<x.args@.len() implies ({
                    let p=#[trigger] x.args@[k];
                    p<i && a[p as int].id!=2
                }) by {assert(x.args@[k]<=1);}
            } else {
                assert(x.args@[0]==i-2 && x.args@[1]==i-1);
                assert forall |k:int| 0<=k<x.args@.len() implies ({
                    let p=#[trigger] x.args@[k];
                    p<i && a[p as int].id!=2
                }) by {assert(k==0 || k==1);}
            }
        } else if 50<=i<66 {assert(leaf(a,i,0));}
        else if i>=66 {
            assert forall |k:int| 0<=k<x.args@.len() implies ({
                let p=#[trigger] x.args@[k];
                p<i && a[p as int].id!=2
            }) by {
                if i==67 && k<16 {assert(triple(a,k));}
            }
        }
    }
}

proof fn selected_ok(t:Expected,d:Seq<Definition>,a:Seq<App>,s:Seq<int>,j:int)
    requires fixed_library(t,d),nested(a,s),0<=j<16,
    ensures expand(d,a,0,4+3*j)==Some(0usize),
{
    crate::conversion::formal_marker();
    let b=selected(j);
    let h=5+j/4;
    let id=branch(j,b);
    let child=2+3*j+b;
    assert(triple(a,j));
    assert(placed_add(a[child],j,b,response(j)));
    assert(head(d,h)==Some(expected_slot(h) as usize));
    assert(expected_slot(h)==b);
    assert(head(d,id)==Some(expected_slot(id) as usize));
    assert(expected_slot(id)==response(j));
    assert(crate::file::definition_at(t,d,h-3) && crate::file::definition_at(t,d,id-3));
    assert(a[child].args@[response(j)]==0);
    assert(expand(d,a,0,0)==Some(0usize));
    assert(expand(d,a,0,child)==Some(0usize));
    assert(a[4+3*j].args@[b]==child);
    assert(expand(d,a,0,4+3*j)==expand(d,a,0,child));
}

proof fn branch_text(t:Expected,c:App,j:int,b:int,p:int,tail:Seq<u8>)
    requires 0<=j<16,0<=b<2,0<=p<4,placed_add(c,j,b,p),
    ensures call_text(t,c.id as int,literals(t,c.args@,0,tail))==add(t,j,b,p,tail),
        forall |k:int| 0<=k<4 ==> #[trigger] c.args@[k]<2,
{
    let w=local(j,b,p);
    reveal_with_fuel(high,2);
    assert(outputs(w,1)==p);
    division::spell_four_local(t,c.args@,w,p,0,tail);
}

proof fn write_add(t:Expected,a:Seq<App>,idx:usize,j:int,b:int,p:int,
    tail:Seq<u8>,rest:Seq<usize>)
    requires clean_names(t.names@),formed(a,t.names@.len() as int,0),
        leaf(a,0,0),leaf(a,1,1),idx<a.len()<=usize::MAX,rest.len()>0,
        0<=j<16,0<=b<2,0<=p<4,placed_add(a[idx as int],j,b,p),
        spells(a,t.names@,0,tail,rest),
    ensures spells(a,t.names@,0,add(t,j,b,p,tail),seq![idx]+rest),
{
    let c=a[idx as int];
    branch_text(t,c,j,b,p,tail);
    write_literals(t,a,c.args@,0,tail,rest);
    assert(ext_equal(c.args@.skip(0),c.args@));
    crate::conversion::formal_marker();
    crate::text::write_application(a,t.names@,idx,rest,literals(t,c.args@,0,tail));
}

proof fn write_product(t:Expected,a:Seq<App>,s:Seq<int>,j:int)
    requires shape(s),nested(a,s),clean_names(t.names@),
        formed(a,t.names@.len() as int,0),0<=j<=64,
        forall |k:int| 0<=k<16 && #[trigger] s[k]>=0 ==> s[k]==response(k),
    ensures spells(a,t.names@,0,entries(t,s,j),a[67].args@.skip(j)+seq![VAR]),
    decreases 64-j,
{
    let xs=a[67].args@;
    if j==64 {
        crate::text::write_end(a,t.names@);
        assert(ext_equal(xs.skip(j)+seq![VAR],seq![VAR]));
    } else {
        write_product(t,a,s,j+1);
        let rest=xs.skip(j+1)+seq![VAR];
        let tail=entries(t,s,j+1);
        assert(ext_equal(xs.skip(j)+seq![VAR],seq![xs[j]]+rest));
        assert(xs[j]==target(s,j));
        if j>=16 || s[j]<0 {
            crate::text::write_leaf(a,t.names@,xs[j],rest,tail);
        } else {
            let c=a[xs[j] as int];
            let done=seq![VAR]+rest;
            let end=seq![41u8,32u8]+tail;
            assert(triple(a,j));
            let left=c.args@[0];
            let right=c.args@[1];
            crate::text::write_close(a,t.names@,rest,tail);
            write_add(t,a,right,j,1,s[j],end,done);
            let more=add(t,j,1,s[j],end);
            write_add(t,a,left,j,0,s[j],more,seq![right]+done);
            assert(ext_equal(seq![left]+(seq![right]+done),c.args@+seq![VAR]+rest));
            crate::conversion::formal_marker();
            crate::text::write_application(a,t.names@,xs[j],rest,add(t,j,0,s[j],more));
        }
    }
}

proof fn write_nested(t:Expected,d:Seq<Definition>,a:Seq<App>,s:Seq<int>)
    requires fixed_library(t,d),crate::text::source(t),t.names@.len()>=129,
        shape(s),nested(a,s),
        forall |j:int| 0<=j<16 && #[trigger] s[j]>=0 ==> s[j]==response(j),
    ensures crate::file::derivation(t,d,call_text(t,2,entries(t,s,0)),a,66,67),
{
    crate::text::names_clean(t);
    nested_shape(a,s);
    assert(formed(a,t.names@.len() as int,0));
    crate::text::write_premise(t,a,66);
    write_product(t,a,s,0);
    let xs=a[67].args@;
    assert(ext_equal(xs.skip(0)+seq![VAR],xs+seq![VAR]+Seq::<usize>::empty()));
    crate::conversion::formal_marker();
    crate::text::write_application(a,t.names@,67,seq![],entries(t,s,0));
    assert(ext_equal(seq![67usize]+Seq::<usize>::empty(),seq![67usize]));
    assert(expand(d,a,0,0)==Some(0usize));
    assert forall |i:int| 0<=i<64 implies ({
        let x=a[66].args@[i];
        let j=#[trigger] a[67].args@[i];
        &&& x<66 && a[x as int].id==0 && a[x as int].args@.len()==0
        &&& j<67 && expand(d,a,0,j as int)==Some(0usize)
        &&& expand(d,a,0,x as int)==expand(d,a,0,j as int)
    }) by {
        if i<16 {selected_ok(t,d,a,s,i);}
    }
}

fn append_branch(t:Expected,c:&App,j:usize,b:usize,Ghost(p):Ghost<int>,
    out:&mut alloc::vec::Vec<u8>)
    requires t.names@.len()>=129,j<16,b<2,0<=p<4,placed_add(*c,j as int,b as int,p),
    ensures forall |tail:Seq<u8>| final(out)@+tail==old(out)@+
        #[trigger] add(t,j as int,b as int,p,tail),
{
    proof {branch_text(t,*c,j as int,b as int,p,seq![]);}
    append_cell(t,c,out);
    assert forall |tail:Seq<u8>| out@+tail==old(out)@+
        #[trigger] add(t,j as int,b as int,p,tail) by {
        branch_text(t,*c,j as int,b as int,p,tail);
    }
}

fn append_slot(t:Expected,a:&alloc::vec::Vec<App>,j:usize,out:&mut alloc::vec::Vec<u8>)
    requires t.names@.len()>=129,j<16,triple(a@,j as int),
    ensures forall |b:Seq<u8>| final(out)@+b==old(out)@+
        #[trigger] slot(t,j as int,response(j as int),b),
{
    let i=2+3*j;
    let ghost k=j as int;
    let ghost p=response(k);
    proof {response_equation(k);}
    out.push(b'(');
    out.push(b' ');
    append(out,t.names[a[i+2].id].0);
    out.push(b' ');
    let ghost start=out@;
    append_branch(t,&a[i],j,0,Ghost(p),out);
    let ghost mid=out@;
    append_branch(t,&a[i+1],j,1,Ghost(p),out);
    let ghost finish=out@;
    out.push(b')');
    out.push(b' ');
    assert forall |b:Seq<u8>| out@+b==old(out)@+ #[trigger] slot(t,k,p,b) by {
        let end=seq![41u8,32u8]+b;
        let right=add(t,k,1,p,end);
        let both=add(t,k,0,p,right);
        assert(ext_equal(out@+b,finish+end));
        assert(finish+end==mid+right);
        assert(mid+right==start+both);
        assert(ext_equal(start+both,old(out)@+slot(t,k,p,b)));
    }
}

// Only the first sixteen positions can contain a meet of two add
// applications. The remaining positions are literal ok columns.
proof fn nested_size(t:Expected,s:Seq<int>,j:int)
    requires crate::reference::established(crate::GENESIS@),crate::text::canonical_text(t),
        s.len()==16,0<=j<=64,
    ensures entries(t,s,j).len()<=1+3*(64-j)+66*(if j<16 {16-j} else {0int}),
    decreases 64-j,
{
    if j<64 {
        nested_size(t,s,j+1);
        crate::text::primitive_names(t);
        if j<16 && s[j]>=0 {
            crate::reference::selected_logic(t,5+j/4);
            let tail=seq![41u8,32u8]+entries(t,s,j+1);
            add_size(t,j,1,s[j],tail);
            add_size(t,j,0,s[j],add(t,j,1,s[j],tail));
        }
    }
}

proof fn add_size(t:Expected,j:int,b:int,p:int,tail:Seq<u8>)
    requires crate::reference::established(crate::GENESIS@),crate::text::canonical_text(t),
        0<=j<16,0<=b<2,
    ensures add(t,j,b,p,tail).len()<=27+tail.len(),
{
    crate::text::primitive_names(t);
    crate::reference::selected_name(t,4*(j/2%2)+2*b+j%2,false);
    reveal_with_fuel(args_text,5);
}

fn product_data(t:Expected,a:&alloc::vec::Vec<App>,Ghost(s):Ghost<Seq<int>>)
    ->(out:alloc::vec::Vec<u8>)
    requires t.names@.len()>=129,nested(a@,s),shape(s),
        forall |j:int| 0<=j<16 && #[trigger] s[j]>=0 ==> s[j]==response(j),
    ensures out@==call_text(t,2,entries(t,s,0)),
        crate::text::canonical_text(t) && sized_reference(t) ==> out.len()<=1257,
{
    let mut out=alloc::vec::Vec::new();
    out.push(b'(');
    out.push(b' ');
    append(&mut out,t.names[2].0);
    out.push(b' ');
    assert(ext_equal(out@+entries(t,s,0),call_text(t,2,entries(t,s,0))));
    let mut j=0usize;
    while j<64
        invariant j<=64,nested(a@,s),t.names@.len()>=129,
            forall |k:int| 0<=k<16 && #[trigger] s[k]>=0 ==> s[k]==response(k),
            out@+entries(t,s,j as int)==call_text(t,2,entries(t,s,0)),
        decreases 64-j,
    {
        let ghost prev=out@;
        let k=a[67].args[j];
        assert(k==target(s,j as int));
        if k!=0 {
            assert(triple(a@,j as int));
            append_slot(t,a,j,&mut out);
            assert(out@+entries(t,s,j+1)==prev+slot(t,j as int,response(j as int),entries(t,s,j+1)));
        } else {
            append(&mut out,t.names[0].0);
            out.push(b' ');
            assert(ext_equal(out@+entries(t,s,j+1),prev+entries(t,s,j as int)));
        }
        j+=1;
    }
    out.push(b')');
    assert(ext_equal(out@,call_text(t,2,entries(t,s,0))));
    proof {
        if crate::text::canonical_text(t) && sized_reference(t) {
            crate::text::primitive_names(t);
            nested_size(t,s,0);
        }
    }
    out
}

spec fn sum_ids(w:Wiring)->Seq<usize> {
    Seq::new(64,|i:int|(89+summand(w,i)) as usize)
}

proof fn product_bits(t:Expected,d:Seq<Definition>,a:Seq<App>,w:Wiring,i:int)
    requires fixed_library(t,d),connected(w,table(w)),shape(table(w)),0<=i<=64,
        instance(d,sum_ids(w),a),forall |j:int| 0<=j<16 ==> #[trigger] correct(table(w),j),
    ensures column_bytes(t,a,i)==bits(t,w,w.value,i),
    decreases 64-i,
{
    if i<64 {
        product_bits(t,d,a,w,i+1);
        diagonal(w,table(w),i);
        let c=a[i+2];
        assert(c.id==sum_ids(w)[i] && c.id==89+summand(w,i));
        assert(head(d,c.id as int)==Some(expected_slot(c.id as int) as usize));
        assert(c.args@.len()==2 && c.args@[0]<=1 && c.args@[1]<=1);
        spell_binary(t,c.args@,digit(w.value as int,i),bits(t,w,w.value,i+1));
    }
}

pub closed spec fn routed(w:Wiring,ids:[usize;64],used:[bool;16])->bool {
    &&& ids@==sum_ids(w)
    &&& forall |j:int| 0<=j<16 ==> (#[trigger] used@[j])==visited(w,j)
}

proof fn fill_routes(w:Wiring,n:int)->(r:([usize;64],[bool;16]))
    requires w.subtotal.len()==65,0<=n<=64,
    ensures forall |i:int| 0<=i<n ==> (#[trigger] r.0@[i])==89+summand(w,i),
        forall |j:int| 0<=j<n && j<16 ==> (#[trigger] r.1@[j])==visited(w,j),
    decreases n,
{
    if n==0 {
        (vstd::array::spec_array_fill_for_copy_type::<usize,64>(0usize),
         vstd::array::spec_array_fill_for_copy_type::<bool,16>(false))
    } else {
        let i=n-1;
        let (a,b)=fill_routes(w,i);
        (vstd::array::spec_array_update(a,i,(89+summand(w,i)) as usize),
         if i<16 {vstd::array::spec_array_update(b,i,visited(w,i))} else {b})
    }
}

pub proof fn product_routes(t:Expected,d:Seq<Definition>,refs:u64,x:u64,y:u64,z:u64)
    ->(r:([usize;64],[bool;16]))
    requires fixed_library(t,d),direct_slots(23,refs,y,z),
    ensures routed(replay(d,x,y),r.0,r.1),
        replay(d,x,y)==build(x,y),replay_table(d,replay(d,x,y))==table(build(x,y)),
        replay(d,x,y).value==(x as int)*(y as int)%18446744073709551616int,
{
    replay_matches(t,d,x,y);
    replay_entries(t,d,replay(d,x,y));
    construct_path(x,y);
    let w=replay(d,x,y);
    let (ids,used)=fill_routes(w,64);
    assert(ext_equal(ids@,sum_ids(w)));
    (ids,used)
}

pub fn product_source(t:Expected,p:&alloc::vec::Vec<usize>,ids:&[usize;64],used:&[bool;16],
    Ghost(d):Ghost<Seq<Definition>>,Ghost(refs):Ghost<u64>,Ghost(x):Ghost<u64>,
    Ghost(y):Ghost<u64>,Ghost(z):Ghost<u64>)->(src:alloc::vec::Vec<u8>)
    requires crate::text::canonical_text(t),crate::text::source(t),fixed_library(t,d),
        t.bodies@.len()==126,t.labels@.len()==2,projections(d,p@),
        direct_slots(23,refs,y,z),routed(replay(d,x,y),*ids,*used),
    ensures sized_reference(t) ==> sized_pair(src@), ({
        let w=replay(d,x,y);
        &&& w.value==(x as int)*(y as int)%18446744073709551616int
        &&& exists |u:Expected| #[trigger] constructed(t,u,d,src@) &&
            bodies(u,0,x,y) && pair(u,0,replay_table(d,w),w,w.value)
    }),
{
    let ghost w=replay(d,x,y);
    let ghost s=table(w);
    proof {
        replay_matches(t,d,x,y);
        replay_entries(t,d,w);
        make_board(x,y);
        product(s,w);
        assert forall |j:int| 0<=j<16 implies head(d,5+j/4)==Some(#[trigger] selected(j) as usize)
            && head(d,branch(j,selected(j)))==Some(response(j) as usize)
            && (s[j]>=0 ==> s[j]==response(j)) by {
            let h=branch(j,selected(j));
            assert(head(d,5+j/4)==Some(expected_slot(5+j/4) as usize));
            assert(head(d,h)==Some(expected_slot(h) as usize));
        }
        assert forall |j:int| 0<=j<16 implies (#[trigger] used@[j])==(s[j]>=0) by {
            response_equation(j);
        }
    }
    let cells=vstd::slice::slice_to_vec(ids.as_slice());
    assert forall |i:int| 0<=i<64 implies 89<= #[trigger] cells@[i]<97 by {
        assert(cells@[i]==sum_ids(w)[i]);
    }
    let a=select_board(&cells,p,Ghost(t),Ghost(d));
    let b=nested_board(p,used,Ghost(d),Ghost(s));
    proof {
        write_board(t,d,a@,cells@);
        product_bits(t,d,a@,w,0);
        write_nested(t,d,b@,s);
    }
    let first=board_data(t,&a,Ghost(d),Ghost(cells@));
    let second=product_data(t,&b,Ghost(s));
    let src=paired_source(t,first.as_slice(),second.as_slice(),Ghost(d),Ghost(a@),Ghost(b@));
    proof {
        let u=choose |u:Expected| #[trigger] crate::text::replaced(t,u,first@,second@)
            && crate::text::canonical_text(u) && fixed_library(u,d) && crate::file::expanded(u)
            && crate::pairing(u.labels@)==crate::pairing(t.labels@);
        assert(constructed(t,u,d,src@));
        assert(same_names(t,u));
        same_bits(t,u,w,w.value,0);
        same_entries(t,u,s,0);
        assert(bodies(u,0,x,y) && pair(u,0,replay_table(d,w),w,w.value));
    }
    src
}

// Count the positions consumed by the triangular schedule. Each stage
// also stores its incoming zero before the 64-k outgoing flags.
pub open spec fn positions(k:int)->int
    decreases 64-k,
{
    if k>=64 {0int} else {64-k+positions(k+1)}
}

pub proof fn replay_checked(t:Expected,m:Seq<u8>,row:int,refs:u64,x:u64,y:u64,z:u64)
    -> (d:Seq<Definition>)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,t.rows@.len() as usize),crate::text::canonical_text(t),
        crate::reference::verified_prefix(t,m),direct_slots(23,refs,y,z),
    ensures fixed_library(t,d),positions(0)==2080,positions(0)+64==2144,({
        let b=replay(d,x,y);
        let a=replay_table(d,b);
        &&& b==build(x,y) && connected(b,a) && shape(a)
        &&& b.value==x*y%18446744073709551616int
        &&& bodies(t,row,x,y) <==> pair(t,row,a,b,b.value)
        &&& forall |w:Wiring,s:Seq<int>,v:u64|
            w.x==x && w.y==y && #[trigger] pair(t,row,s,w,v) ==> ({
                &&& active(w,b) && s==a && v==b.value
                &&& v==division::checked_output(t.source.0@,m,t.rows@.len() as usize,row)
                &&& s[1]== -1 && s[3]== -1 && s[9]== -1 && s[11]== -1
            })
    }),
{
    let d=choose |d:Seq<Definition>| #[trigger] fixed_library(t,d);
    assert(positions(0)==2080) by(compute_only);
    replay_matches(t,d,x,y);
    construct_path(x,y);
    let b=replay(d,x,y);
    replay_entries(t,d,b);
    let a=replay_table(d,b);
    characterize(t,m,t.rows@.len() as usize,row,x,y);
    if pair(t,row,a,b,b.value) {
        from_pair(t.source.0@,m,t.rows@.len() as usize,t,row,a,b,b.value);
    }
    assert forall |w:Wiring,s:Seq<int>,v:u64|
        w.x==x && w.y==y && #[trigger] pair(t,row,s,w,v) implies ({
            &&& active(w,b) && s==a && v==b.value
            &&& v==division::checked_output(t.source.0@,m,t.rows@.len() as usize,row)
            &&& s[1]== -1 && s[3]== -1 && s[9]== -1 && s[11]== -1
        }) by {
        from_pair(t.source.0@,m,t.rows@.len() as usize,t,row,s,w,v);
    }
    d
}

}
