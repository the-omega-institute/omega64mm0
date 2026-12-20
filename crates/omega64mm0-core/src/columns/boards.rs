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
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a,base);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a*2,base);
        assert((u as int)==a%base);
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

}
