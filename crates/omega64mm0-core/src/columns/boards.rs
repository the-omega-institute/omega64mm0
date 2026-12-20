//! Routed meet boards. The independent request fixes both columns, even
//! where the second input masks out the first. All code here is erased.
use super::*;

verus! {

pub open spec fn exchange(x:u64,n:u64,mask:u64)->u64 {
    let delta=(x^(x>>n))&mask;
    x^(delta^(delta<<n))
}

pub open spec fn transpose(x:u64)->u64 {
    let a=exchange(x,7,47851476196393130);
    let b=exchange(a,14,225176545447116);
    exchange(b,28,4042322160)
}

pub proof fn transposed(t:Expected,d:Seq<Definition>,x:u64,i:u64)
    requires fixed_library(t,d),i<64,
    ensures ({
        let j=crate::reference::transpose_index(i as int);
        &&& 0<=j<64
        &&& crate::reference::transpose_index(j)==i
        &&& head(d,25+i)==Some(j as usize)
        &&& ((transpose(x)>>i)&1)==((x>>(j as u64))&1)
    }),
{
    let j=(8*(i%8)+i/8) as u64;
    assert(j==crate::reference::transpose_index(i as int));
    assert(crate::reference::transpose_index(j as int)==i);
    assert(head(d,25+i)==Some(expected_slot(25+i) as usize));
    let a=exchange(x,7,47851476196393130);
    let b=exchange(a,14,225176545447116);
    let c=transpose(x);
    assert(((c>>i)&1)==((x>>j)&1)) by(bit_vector)
        requires i<64,j==8*(i%8)+i/8,
            a==x^(((x^(x>>7))&47851476196393130)^(((x^(x>>7))&47851476196393130)<<7)),
            b==a^(((a^(a>>14))&225176545447116)^(((a^(a>>14))&225176545447116)<<14)),
            c==b^(((b^(b>>28))&4042322160)^(((b^(b>>28))&4042322160)<<28));
}

pub proof fn split_board(x:u64)
    ensures (x&9241421688590303745)|(x&9205322385119247870)==x,
        ((x&9241421688590303745)&(x&9205322385119247870))==0,
{
    assert((x&9241421688590303745)|(x&9205322385119247870)==x) by(bit_vector);
    assert(((x&9241421688590303745)&(x&9205322385119247870))==0) by(bit_vector);
}

pub proof fn masks(i:u64)
    requires i<64,
    ensures ((9241421688590303745u64>>i)&1)==1 <==> i/8==i%8,
        ((9205322385119247870u64>>i)&1)==1 <==> i/8!=i%8,
        ((1024819115206086200u64>>i)&1)==1 <==> i<60 && i%6>=3,
{
    assert(((9241421688590303745u64>>i)&1)==1 <==> i/8==i%8) by(bit_vector) requires i<64;
    assert(((9205322385119247870u64>>i)&1)==1 <==> i/8!=i%8) by(bit_vector) requires i<64;
    assert(((1024819115206086200u64>>i)&1)==1 <==> i<60 && i%6>=3)
        by(bit_vector) requires i<64;
}

// The VM contributes zero for a complementary shift of 64. Only
// distances below 64 are allowed in a source row.
pub open spec fn rotated(x:u64,y:u64,left:bool)->u64 {
    if y==0 {x}
    else if left {(x<<y)|(x>>((64-y) as u64))}
    else {(x>>y)|(x<<((64-y) as u64))}
}

pub open spec fn range_mask(y:u64,left:bool)->u64 {
    if left {u64::MAX<<y} else {u64::MAX>>y}
}

pub proof fn shift_column(x:u64,y:u64,left:bool,i:u64)
    requires y<64,i<64,
    ensures ({
        let j=if left {(i+64-y)%64} else {(i+y)%64};
        &&& ((rotated(x,y,left)>>i)&1)==((x>>(j as u64))&1)
        &&& ((range_mask(y,left)>>i)&1)==1 <==> (if left {i>=y} else {i+y<64})
    }),
{
    let j=(if left {(i+64-y)%64} else {(i+y)%64}) as u64;
    let r=rotated(x,y,left);
    let m=range_mask(y,left);
    let k=(64-y) as u64;
    if left {
        assert(((m>>i)&1)==1 <==> i>=y) by(bit_vector)
            requires i<64,y<64,m==u64::MAX<<y;
        assert(((r>>i)&1)==((x>>j)&1)) by(bit_vector)
            requires i<64,y<64,j==(i+64-y)%64,k==64-y,
                r==if y==0 {x} else {(x<<y)|(x>>k)};
    } else {
        assert(((m>>i)&1)==1 <==> i+y<64) by(bit_vector)
            requires i<64,y<64,m==u64::MAX>>y;
        assert(((r>>i)&1)==((x>>j)&1)) by(bit_vector)
            requires i<64,y<64,j==(i+y)%64,k==64-y,
                r==if y==0 {x} else {(x>>y)|(x<<k)};
    }
}

pub proof fn trimmed(x:u64,y:u64,left:bool)
    requires y<64,
    ensures (rotated(x,y,left)&range_mask(y,left))==if left {x<<y} else {x>>y},
{
    let k=(64-y) as u64;
    let r=rotated(x,y,left);
    if left {
        assert((r&(u64::MAX<<y))==x<<y) by(bit_vector)
            requires y<64,k==64-y,r==if y==0 {x} else {(x<<y)|(x>>k)};
    } else {
        assert((r&(u64::MAX>>y))==x>>y) by(bit_vector)
            requires y<64,k==64-y,r==if y==0 {x} else {(x>>y)|(x<<k)};
    }
}

proof fn shift_number(x:u64,y:u64)
    requires y<64,
    ensures radix(y as int)>0,
        (x>>y) as int==(x as int)/radix(y as int),
        (x<<y) as int==(x as int)*radix(y as int)%18446744073709551616int,
    decreases y,
{
    if y==0 {
        assert(x<<y==x && x>>y==x) by(bit_vector) requires y==0;
    } else {
        let p=(y-1) as u64;
        shift_number(x,p);
        let b=radix(p as int);
        let u=x<<p;
        let base=18446744073709551616int;
        assert(radix(y as int)==2*b);
        assert((x>>y)==(x>>p)/2u64) by(bit_vector) requires 0<y<64,p==y-1;
        vstd::arithmetic::div_mod::lemma_div_denominator(x as int,b,2);
        assert(x<<y==u<<1) by(bit_vector) requires 0<y<64,p==y-1,u==x<<p;
        assert((u<<1)==u.wrapping_add(u)) by(bit_vector);
        assert((u<<1) as int==((u as int)*2)%base);
        let a=(x as int)*b;
        assert((x as int)*(2*b)==a*2) by(nonlinear_arith) requires a==x*b;
        assert((u as int)==a%base);
        vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(a,2,base);
        assert(((u as int)*2)%base==(a*2)%base);
        assert((x<<y) as int==(a*2)%base);
    }
}

pub open spec fn supported(op:u64)->bool {
    op==1 || op==2 || op==3 || op==20 || op==28 || op==29
}

pub open spec fn valid(op:u64,refs:u64,y:u64,z:u64)->bool {
    &&& supported(op) && z==0
    &&& if op==28 || op==29 {refs<4 && y<64} else {refs<2 && y==0}
}

pub open spec fn source(op:u64,x:u64,y:u64)->u64 {
    if op==3 {transpose(x)}
    else if op==28 || op==29 {rotated(x,y,op==28)}
    else {x}
}

pub open spec fn mask(op:u64,y:u64)->u64 {
    if op==1 {9241421688590303745u64}
    else if op==2 {9205322385119247870u64}
    else if op==3 {u64::MAX}
    else if op==20 {1024819115206086200u64}
    else {range_mask(y,op==28)}
}

// Supply x and y only after resolving the original slots. A valid shift
// with distance zero must still use both slots in the source layout.
pub open spec fn pair(t:Expected,row:int,op:u64,refs:u64,x:u64,y:u64,z:u64,out:u64)->bool {
    &&& valid(op,refs,y,z)
    &&& logic_pair(t,row,5,source(op,x,y),mask(op,y),out)
}

pub proof fn invalid(t:Expected,row:int,op:u64,refs:u64,x:u64,y:u64,z:u64)
    requires supported(op),
        refs>=8 || refs&4!=0 || z!=0 ||
        (if op==28 || op==29 {y>=64} else {refs&2!=0 || y!=0}),
    ensures forall |v:u64| !#[trigger] pair(t,row,op,refs,x,y,z,v),
{
    unused_slots(if op==28 || op==29 {22u64} else {32u64},refs,y,z);
}

// Each retained position has its prescribed source. The transpose projection
// in the library and the emitted 3-stage exchange agree at every position.
pub proof fn replay(t:Expected,m:Seq<u8>,row:int,op:u64,refs:u64,x:u64,y:u64,z:u64)
    -> (d:Seq<Definition>)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,t.rows@.len() as usize),crate::text::canonical_text(t),
        crate::reference::verified_prefix(t,m),valid(op,refs,y,z),
    ensures fixed_library(t,d),({
        let a=source(op,x,y);
        let b=mask(op,y);
        let v=logic_pack(d,5,a,b,0);
        &&& v==(a&b)
        &&& op==3 ==> v==transpose(x)
        &&& op==28 ==> v==x*radix(y as int)%18446744073709551616int
        &&& op==29 ==> v==(x as int)/radix(y as int)
        &&& pair(t,row,op,refs,x,y,z,v as u64) <==>
            (exists |r:u64| #[trigger] pair(t,row,op,refs,x,y,z,r))
        &&& forall |r:u64| #[trigger] pair(t,row,op,refs,x,y,z,r) ==>
            r==v && r==division::checked_output(t.source.0@,m,t.rows@.len() as usize,row)
    }),
{
    let a=source(op,x,y);
    let b=mask(op,y);
    let d=replay_logic(t,m,row,5,a,b);
    let v=logic_pack(d,5,a,b,0) as u64;
    if op==3 {
        assert(a&u64::MAX==a) by(bit_vector);
    } else if op==28 || op==29 {
        trimmed(x,y,op==28);
        shift_number(x,y);
    }
    if pair(t,row,op,refs,x,y,z,v) {
        assert(exists |r:u64| #[trigger] pair(t,row,op,refs,x,y,z,r));
    }
    d
}

// Equal readouts are characterized by lost input positions, at a fixed
// distance. The transpose has no such positions.
pub open spec fn retained(op:u64,y:u64)->u64 {
    if op==28 {u64::MAX>>y}
    else if op==29 {u64::MAX<<y}
    else {mask(op,y)}
}

pub proof fn routing(t:Expected,d:Seq<Definition>,op:u64,x:u64,y:u64,i:u64)
    requires fixed_library(t,d),supported(op),y<64,i<64,
    ensures ({
        let j=if op==3 {8*(i%8)+i/8} else if op==28 {(i+64-y)%64}
            else if op==29 {(i+y)%64} else {i as int};
        let keep=if op==1 {i/8==i%8} else if op==2 {i/8!=i%8}
            else if op==20 {i<60 && i%6>=3} else if op==28 {i>=y}
            else if op==29 {i+y<64} else {true};
        &&& 0<=j<64
        &&& ((source(op,x,y)>>i)&1)==((x>>(j as u64))&1)
        &&& ((mask(op,y)>>i)&1)==1 <==> keep
    }),
{
    if op==3 {
        transposed(t,d,x,i);
        assert(((u64::MAX>>i)&1)==1) by(bit_vector) requires i<64;
    } else if op==28 || op==29 {
        shift_column(x,y,op==28,i);
    } else {masks(i);}
}

proof fn inverse(t:Expected,d:Seq<Definition>,x:u64,i:u64)
    requires fixed_library(t,d),i<64,
    ensures transpose(transpose(x))>>i==x>>i,
    decreases 64-i,
{
    let r=transpose(transpose(x));
    let j=crate::reference::transpose_index(i as int) as u64;
    transposed(t,d,transpose(x),i);
    transposed(t,d,x,j);
    assert((r>>i)&1==(x>>i)&1);
    if i==63 {
        assert(r>>i==x>>i) by(bit_vector) requires i==63,(r>>i)&1==(x>>i)&1;
    } else {
        let k=(i+1) as u64;
        inverse(t,d,x,k);
        assert(r>>i==x>>i) by(bit_vector)
            requires i<63,k==i+1,r>>k==x>>k,(r>>i)&1==(x>>i)&1;
    }
}

pub proof fn lost_bits(t:Expected,d:Seq<Definition>,op:u64,x:u64,u:u64,y:u64)
    requires fixed_library(t,d),supported(op),y<64,
    ensures (source(op,x,y)&mask(op,y))==(source(op,u,y)&mask(op,y))
        <==> (x^u)&retained(op,y)==0,
{
    if op==3 {
        inverse(t,d,x,0);
        inverse(t,d,u,0);
        let a=transpose(x);
        let b=transpose(u);
        let l=transpose(a);
        let r=transpose(b);
        assert(l==x && r==u) by(bit_vector)
            requires l>>0u64==x>>0u64,r>>0u64==u>>0u64;
        assert((a&u64::MAX)==(b&u64::MAX) <==> a==b) by(bit_vector);
        assert((x^u)&u64::MAX==0 <==> x==u) by(bit_vector);
    } else if op==28 || op==29 {
        trimmed(x,y,op==28);
        trimmed(u,y,op==28);
        if op==28 {
            assert(x<<y==u<<y <==> (x^u)&(u64::MAX>>y)==0) by(bit_vector) requires y<64;
        } else {
            assert(x>>y==u>>y <==> (x^u)&(u64::MAX<<y)==0) by(bit_vector) requires y<64;
        }
    } else {
        let b=mask(op,y);
        assert(x&b==u&b <==> (x^u)&b==0) by(bit_vector);
    }
}

// Axis j marks the 32 addresses whose j-th bit is set.
pub open spec fn axis(j:u64)->u64 {
    if j==0 {12297829382473034410u64} else if j==1 {14757395258967641292u64}
    else if j==2 {17361641481138401520u64} else if j==3 {18374966859414961920u64}
    else if j==4 {18446462603027742720u64} else {18446744069414584320u64}
}

pub open spec fn clause(x:u64,y:u64,j:u64)->u64 {
    if (x>>j)&1==0 {u64::MAX} else if (y>>j)&1==0 {!axis(j)} else {axis(j)}
}

pub open spec fn plane_half(x:u64,y:u64,upper:bool)->u64 {
    if upper {clause(x,y,3)&clause(x,y,4)&clause(x,y,5)}
    else {clause(x,y,0)&clause(x,y,1)&clause(x,y,2)}
}

pub open spec fn separated(upper:bool)->u64 {
    if upper {!((axis(3)&axis(4))|(axis(4)&axis(5)))}
    else {!((axis(0)&axis(1))|(axis(1)&axis(2))|(axis(2)&axis(3)))}
}

pub proof fn axis_bit(i:u64,j:u64)
    requires i<64,j<6,
    ensures (axis(j)>>i)&1==(i>>j)&1,
{
    let a=axis(j);
    assert((a>>i)&1==(i>>j)&1) by(bit_vector)
        requires i<64,j<6,a==if j==0 {12297829382473034410u64}
            else if j==1 {14757395258967641292u64} else if j==2 {17361641481138401520u64}
            else if j==3 {18374966859414961920u64} else if j==4 {18446462603027742720u64}
            else {18446744069414584320u64};
}

proof fn required_bit(x:u64,y:u64,i:u64,j:u64)
    requires x<64,y<64,y&(!x)==0,i<64,j<6,
    ensures ((clause(x,y,j)>>i)&1)==1 <==> (((i&x)^y)>>j)&1==0,
{
    axis_bit(i,j);
    let w=clause(x,y,j);
    let a=axis(j);
    assert(((w>>i)&1)==1 <==> (((i&x)^y)>>j)&1==0) by(bit_vector)
        requires x<64,y<64,y&(!x)==0,i<64,j<6,(a>>i)&1==(i>>j)&1,
            w==if (x>>j)&1==0 {u64::MAX} else if (y>>j)&1==0 {!a} else {a};
}

pub proof fn plane_at(x:u64,y:u64,i:u64)
    requires x<64,y<64,y&(!x)==0,i<64,
    ensures (((plane_half(x,y,false)&plane_half(x,y,true))>>i)&1)==1 <==> i&x==y,
{
    required_bit(x,y,i,0); required_bit(x,y,i,1); required_bit(x,y,i,2);
    required_bit(x,y,i,3); required_bit(x,y,i,4); required_bit(x,y,i,5);
    let a=clause(x,y,0); let b=clause(x,y,1); let c=clause(x,y,2);
    let d=clause(x,y,3); let e=clause(x,y,4); let f=clause(x,y,5);
    let z=(i&x)^y;
    assert((((a&b&c)&(d&e&f))>>i)&1==1 <==> i&x==y) by(bit_vector)
        requires i<64,x<64,y<64,z==(i&x)^y,
            ((a>>i)&1==1 <==> (z>>0u64)&1==0),((b>>i)&1==1 <==> (z>>1u64)&1==0),
            ((c>>i)&1==1 <==> (z>>2u64)&1==0),((d>>i)&1==1 <==> (z>>3u64)&1==0),
            ((e>>i)&1==1 <==> (z>>4u64)&1==0),((f>>i)&1==1 <==> (z>>5u64)&1==0);
}

pub proof fn no11_at(i:u64)
    requires i<64,
    ensures (((separated(false)&separated(true))>>i)&1)==1 <==> i&(i>>1)==0,
{
    axis_bit(i,0); axis_bit(i,1); axis_bit(i,2);
    axis_bit(i,3); axis_bit(i,4); axis_bit(i,5);
    let a=axis(0); let b=axis(1); let c=axis(2);
    let d=axis(3); let e=axis(4); let f=axis(5);
    let m=separated(false)&separated(true);
    assert((m>>i)&1==1 <==> i&(i>>1)==0) by(bit_vector)
        requires i<64,m==(!((a&b)|(b&c)|(c&d)))&(!((d&e)|(e&f))),
            (a>>i)&1==(i>>0u64)&1,(b>>i)&1==(i>>1u64)&1,(c>>i)&1==(i>>2u64)&1,
            (d>>i)&1==(i>>3u64)&1,(e>>i)&1==(i>>4u64)&1,(f>>i)&1==(i>>5u64)&1;
}

pub open spec fn endpoint(x:u64,y:u64)->u64 {
    (x|(x<<3))^(y<<3)
}

pub open spec fn swap(x:u64)->u64 {x^(x>>3)}

pub proof fn endpoints(x:u64,y:u64)
    requires x<8,y<8,
    ensures endpoint(x,y)<64,endpoint(x,y)==8*(x^y)+x,
        endpoint(x,y)%8==x,(endpoint(x,y)%8)^(endpoint(x,y)/8)==y,
        swap(endpoint(x,y))==endpoint(y,x),
{
    let r=endpoint(x,y);
    assert(r<64 && r==8*(x^y)+x && r%8==x && (r%8)^(r/8)==y &&
        r^(r>>3)==(y|(y<<3))^(x<<3)) by(bit_vector)
        requires x<8,y<8,r==(x|(x<<3))^(y<<3);
}

pub proof fn unpack(x:u64)
    requires x<64,
    ensures endpoint(x%8,(x%8)^(x/8))==x,swap(x)<64,
        swap(x)==x^(x/8),swap(swap(x))==x,
{
    let a=x%8;
    let b=a^(x/8);
    assert(b<8 && (a|(a<<3))^(b<<3)==x && x^(x>>3)<64 &&
        x^(x>>3)==x^(x/8) && (x^(x>>3))^((x^(x>>3))>>3)==x)
        by(bit_vector) requires x<64,a==x%8,b==a^(x/8);
}

pub open spec fn zoom_body(x:u64)->u64 {
    (x&17293822569102704640)|((x&18014398509481983)<<6)
}

pub open spec fn zoom(x:u64,y:u64)->u64 {
    zoom_body(x)^(9223372036854775808u64|y)
}

pub proof fn zoom_layout(x:u64,y:u64,i:u64)
    requires y<64,i<9,
    ensures zoom(x,y)&63==y,
        zoom(x,y)>>60==(x>>60)^8,
        (zoom(x,y)>>((6*i+6) as u64))&63==(x>>((6*i) as u64))&63,
        zoom(x,y)==((x^0x8000000000000000u64)&0xf000000000000000u64)
            |(((x<<6)|y)&0x0fffffffffffffffu64),
{
    let z=zoom(x,y);
    let j=(6*i) as u64;
    let k=(6*i+6) as u64;
    assert(z&63==y && z>>60==(x>>60)^8 &&
        (z>>k)&63==(x>>j)&63 &&
        z==((x^0x8000000000000000u64)&0xf000000000000000u64)|(((x<<6)|y)&0x0fffffffffffffffu64))
        by(bit_vector) requires i<9,y<64,j==6*i,k==6*i+6,
            z==((x&17293822569102704640)|((x&18014398509481983)<<6))^(9223372036854775808u64|y);
}

pub proof fn zoom_loss(x:u64,y:u64,u:u64,v:u64)
    requires y<64,v<64,
    ensures zoom(x,y)==zoom(u,v) <==> y==v && (x^u)&(!(63u64<<54))==0,
{
    let a=zoom(x,y);
    let b=zoom(u,v);
    assert(a==b <==> y==v && (x^u)&(!(63u64<<54))==0) by(bit_vector)
        requires y<64,v<64,
            a==((x&17293822569102704640)|((x&18014398509481983)<<6))^(9223372036854775808u64|y),
            b==((u&17293822569102704640)|((u&18014398509481983)<<6))^(9223372036854775808u64|v);
}

// Five address operations use two three-bit ends or one six-bit slot.
// Preserve raw reference bits separately from the resolved arguments.
pub open spec fn address_domain(op:u64,refs:u64,x:u64,y:u64,z:u64)->bool {
    &&& z==0
    &&& if op==5 {refs<4 && y<64}
        else if op==15 {refs<4 && x<64 && y<64 && y&(!x)==0}
        else if op==16 {refs<4 && x<8 && y<8}
        else if op==18 {refs<2 && x<64 && y==0}
        else {op==19 && refs==0 && x==0 && y==0}
}

pub open spec fn address_inputs(op:u64,x:u64,y:u64)->(int,u64,u64) {
    if op==5 {(13int,zoom_body(x),9223372036854775808u64|y)}
    else if op==15 {(5int,plane_half(x,y,false),plane_half(x,y,true))}
    else if op==16 {(13int,x|(x<<3),y<<3)}
    else if op==18 {(13int,x,x>>3)}
    else {(5int,separated(false),separated(true))}
}

pub open spec fn address_pair(t:Expected,row:int,op:u64,refs:u64,x:u64,y:u64,z:u64,v:u64)->bool {
    let (base,a,b)=address_inputs(op,x,y);
    &&& address_domain(op,refs,x,y,z)
    &&& logic_pair(t,row,base,a,b,v)
}

// Resolve the two column words from raw operands. Only the checked
// column constructor below this step supplies the literal arguments.
fn exchange_bits(x:u64,n:u64,mask:u64)->(v:u64)
    requires n<64,
    ensures v==exchange(x,n,mask),
{
    let d=(x^(x>>n))&mask;
    x^(d^(d<<n))
}

fn axis_word(j:u64)->(a:u64)
    requires j<6,
    ensures a==axis(j),
{
    let words=[0xaaaaaaaaaaaaaaaau64,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,
        0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000];
    if j==0 {} else if j==1 {} else if j==2 {} else if j==3 {} else if j==4 {}
    words[j as usize]
}

fn plane_axis(x:u64,y:u64,j:u64)->(a:u64)
    requires j<6,
    ensures a==clause(x,y,j),
{
    if (x>>j)&1==0 {u64::MAX} else if (y>>j)&1==0 {!axis_word(j)} else {axis_word(j)}
}

pub(super) fn route(op:u64,x:u64,y:u64,Ghost(refs):Ghost<u64>,Ghost(z):Ghost<u64>)
    ->(v:(usize,u64,u64))
    requires logic_slots(op,refs,x,y,z),
    ensures (v.0 as int,v.1,v.2)==logic_inputs(op,x,y),
{
    if op==1 {(5,x,9241421688590303745)}
    else if op==2 {(5,x,9205322385119247870)}
    else if op==20 {(5,x,1024819115206086200)}
    else if op==3 {
        let a=exchange_bits(x,7,47851476196393130);
        let b=exchange_bits(a,14,225176545447116);
        (5,exchange_bits(b,28,4042322160),u64::MAX)
    } else if op==28 || op==29 {
        let a=if y==0 {x} else if op==28 {(x<<y)|(x>>(64-y))} else {(x>>y)|(x<<(64-y))};
        (5,a,if op==28 {u64::MAX<<y} else {u64::MAX>>y})
    } else if op==5 {
        (13,(x&17293822569102704640)|((x&18014398509481983)<<6),9223372036854775808|y)
    } else if op==15 {
        (5,plane_axis(x,y,0)&plane_axis(x,y,1)&plane_axis(x,y,2),
            plane_axis(x,y,3)&plane_axis(x,y,4)&plane_axis(x,y,5))
    } else if op==16 {(13,x|(x<<3),y<<3)}
    else if op==18 {(13,x,x>>3)}
    else if op==19 {
        (5,!((axis_word(0)&axis_word(1))|(axis_word(1)&axis_word(2))|(axis_word(2)&axis_word(3))),
            !((axis_word(3)&axis_word(4))|(axis_word(4)&axis_word(5))))
    } else {(if op==26 {9} else if op==27 {13} else {5},x,y)}
}

pub proof fn reject_address(t:Expected,row:int,op:u64,refs:u64,x:u64,y:u64,z:u64)
    requires refs>=4 || z!=0 || (op==5 && y>=64) ||
        (op==15 && (x>=64 || y>=64 || x&y!=y)) ||
        (op==16 && (x>=8 || y>=8)) || (op==18 && (refs&2!=0 || x>=64 || y!=0)) ||
        (op==19 && (refs!=0 || x!=0 || y!=0)),
    ensures forall |v:u64| !#[trigger] address_pair(t,row,op,refs,x,y,z,v),
{
    assert(x&y==y <==> y&(!x)==0) by(bit_vector);
    assert(refs<2 ==> refs&2==0) by(bit_vector);
}

pub proof fn address(t:Expected,m:Seq<u8>,row:int,op:u64,refs:u64,x:u64,y:u64,z:u64)
    -> (d:Seq<Definition>)
    requires crate::reference::established(crate::GENESIS@),
        crate::checked(t.source.0@,m,t.rows@.len() as usize),crate::text::canonical_text(t),
        crate::reference::verified_prefix(t,m),address_domain(op,refs,x,y,z),
    ensures fixed_library(t,d),({
        let (base,a,b)=address_inputs(op,x,y);
        let v=logic_pack(d,base,a,b,0) as u64;
        &&& op==5 ==> v==zoom(x,y)
        &&& op==16 ==> v==8*(x^y)+x && v<64
        &&& op==18 ==> v==x^(x/8) && v<64 && swap(v)==x
        &&& op==15 ==> forall |i:u64| i<64 ==> ((#[trigger] (v>>i))&1==1 <==> i&x==y)
        &&& op==19 ==> forall |i:u64| i<64 ==> ((#[trigger] (v>>i))&1==1 <==> i&(i>>1)==0)
        &&& address_pair(t,row,op,refs,x,y,z,v) <==>
            (exists |u:u64| #[trigger] address_pair(t,row,op,refs,x,y,z,u))
        &&& forall |u:u64| #[trigger] address_pair(t,row,op,refs,x,y,z,u) ==>
            u==v && u==division::checked_output(t.source.0@,m,t.rows@.len() as usize,row)
    }),
{
    let (base,a,b)=address_inputs(op,x,y);
    let d=replay_logic(t,m,row,base,a,b);
    let v=logic_pack(d,base,a,b,0) as u64;
    if op==16 {endpoints(x,y);}
    if op==18 {unpack(x);}
    if op==15 {
        assert forall |i:u64| i<64 implies ((#[trigger] (v>>i))&1==1 <==> i&x==y) by {
            plane_at(x,y,i);
        }
    }
    if op==19 {
        assert forall |i:u64| i<64 implies ((#[trigger] (v>>i))&1==1 <==> i&(i>>1)==0) by {
            no11_at(i);
        }
    }
    if address_pair(t,row,op,refs,x,y,z,v) {
        assert(exists |u:u64| #[trigger] address_pair(t,row,op,refs,x,y,z,u));
    }
    d
}

}
