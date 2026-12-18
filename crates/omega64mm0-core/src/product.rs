//! Erased wiring of multiplication from the checked MM0 selectors.
//! Only the final addition is a board in the per-row MMB proof.
use crate::columns::*;
use crate::conversion::Definition;
use crate::file::{accepted, complete_library};
use crate::reference::{established, spelling};
use crate::text::{canonical_text, Expected};
use vstd::arithmetic::div_mod::lemma_add_mod_noop;
use vstd::arithmetic::mul::lemma_mul_is_distributive_add;
use vstd::prelude::*;

verus! {

spec fn gates(d:Seq<Definition>)->bool {
    &&& tables(d)
    &&& forall |k:int| 0<=k<4 ==> #[trigger] head(d,5+k)==Some((k==3) as usize)
}

proof fn recover(t:Expected,mmb:Seq<u8>,d:Seq<Definition>)
    requires established(crate::GENESIS@),canonical_text(t),accepted(mmb,t),complete_library(t,d),
    ensures gates(d),
{
    crate::file::accepted_source(mmb,t);
    let v=choose |v:Expected| canonical_text(v) && #[trigger] table_sources(v) && spelling(v);
    same_tables(t,v);
    tables_from_text(t,d);
    assert forall |k:int| 0<=k<4 implies #[trigger] head(d,5+k)==Some((k==3) as usize) by {
        let u=(k/2) as u64;
        let v=(k%2) as u64;
        logic_entry(t,mmb,d,5,u,v,0);
        assert((u>>0usize)&1==u && (v>>0usize)&1==v &&
            ((u&v)>>0usize)&1==if u==1 && v==1 {1u64} else {0u64}) by(bit_vector)
            requires u<=1,v<=1;
        assert(logic_id(5,u,v,0)==5+k);
    }
}

// Insert the selected meet output in the middle slot of the add table.
// The projected argument index encodes twice the output bit plus carry.
spec fn cell_code(d:Seq<Definition>,a:int,x:int,v:int,c:int)->int {
    let b=head(d,5+2*x+v).unwrap() as int;
    head(d,pair_id(4*a+2*b+c,false)).unwrap() as int
}

proof fn cell_value(d:Seq<Definition>,a:int,x:int,v:int,c:int)
    requires gates(d),0<=a<2,0<=x<2,0<=v<2,0<=c<2,
    ensures ({
        let p=cell_code(d,a,x,v,c);
        &&& 0<=p<4
        &&& a+(if v==1 {x} else {0})+c==p/2+2*(p%2)
    }),
{
    assert(head(d,5+(2*x+v))==Some((2*x+v==3) as usize));
    let b=if v==1 {x} else {0int};
    let k=4*a+2*b+c;
    table_entry(d,k,false);
    column_identity(a,b,c,false);
    assert(cell_code(d,a,x,v,c)==2*sum_wire(k)+flag_wire(k,false));
}

// The second component is the outgoing carry, even at the word boundary.
spec fn row(d:Seq<Definition>,a:int,x:int,v:int,c:int,n:int)->(int,int)
    decreases n,
{
    if n<=0 {(0,c)} else {
        let p=cell_code(d,a%2,x%2,v,c);
        let tail=row(d,a/2,x/2,v,p%2,n-1);
        (p/2+2*tail.0,tail.1)
    }
}

proof fn row_value(d:Seq<Definition>,a:int,x:int,v:int,c:int,n:int)
    requires gates(d),n>=0,0<=a<radix(n),0<=x<radix(n),0<=v<2,0<=c<2,
    ensures ({
        let r=row(d,a,x,v,c,n);
        &&& 0<=r.0<radix(n) && 0<=r.1<2
        &&& a+(if v==1 {x} else {0})+c==r.0+radix(n)*r.1
    }),
    decreases n,
{
    if n>0 {
        cell_value(d,a%2,x%2,v,c);
        let p=cell_code(d,a%2,x%2,v,c);
        row_value(d,a/2,x/2,v,p%2,n-1);
        let t=row(d,a/2,x/2,v,p%2,n-1);
        assert(radix(n)*t.1==2*(radix(n-1)*t.1)) by(nonlinear_arith)
            requires radix(n)==2*radix(n-1);
    }
}

proof fn word_value(d:Seq<Definition>,a:int,x:int,v:int)
    requires gates(d),0<=a<18446744073709551616int,0<=x<18446744073709551616int,0<=v<2,
    ensures row(d,a,x,v,0,64).0==(a+x*v)%18446744073709551616int,
{
    assert(radix(64)==18446744073709551616) by(compute_only);
    row_value(d,a,x,v,0,64);
    let t=row(d,a,x,v,0,64);
    if v==0 { assert(x*v==0); } else { assert(x*v==x); }
    if t.1==0 { assert(radix(64)*t.1==0); } else { assert(radix(64)*t.1==radix(64)); }
}

// Read the multiplier from its most significant bit. Double the previous
// result and add the selected word using the same MM0 library both times.
spec fn fold_bits(d:Seq<Definition>,x:int,y:int,n:int)->int
    decreases n,
{
    if n<=0 {0} else {
        let a=fold_bits(d,x,y/2,n-1);
        let twice=row(d,a,a,1,0,64).0;
        row(d,twice,x,y%2,0,64).0
    }
}

proof fn fold_value(d:Seq<Definition>,x:int,y:int,n:int)
    requires gates(d),0<=x<18446744073709551616int,n>=0,0<=y<radix(n),
    ensures fold_bits(d,x,y,n)==(x*y)%18446744073709551616int,
    decreases n,
{
    if n>0 {
        let m=18446744073709551616int;
        fold_value(d,x,y/2,n-1);
        let a=fold_bits(d,x,y/2,n-1);
        word_value(d,a,a,1);
        let twice=row(d,a,a,1,0,64).0;
        word_value(d,twice,x,y%2);
        let h=x*(y/2);
        assert(x*y==h+h+x*(y%2)) by(nonlinear_arith)
            requires h==x*(y/2),y==(y/2)+(y/2)+y%2;
        lemma_add_mod_noop(h,h,m);
        assert(twice==(h+h)%m);
        lemma_add_mod_noop(h+h,x*(y%2),m);
        lemma_add_mod_noop(twice,x*(y%2),m);
        assert((twice+x*(y%2))%m==(x*y)%m);
        assert(fold_bits(d,x,y,n)==row(d,twice,x,y%2,0,64).0);
    } else {
        assert(y==0);
        assert(x*y==0);
    }
}

// Both halves retain their original positions. Neither candidate output
// nor any intermediate carry is an input to the two folds.
pub closed spec fn parts(target:Seq<u8>,mmb:Seq<u8>,n:usize,x:u64,y:u64)->(u64,u64) {
    let d=definitions(checked_target(target,mmb,n));
    let lo=y & 0xffffffffu64;
    let hi=y & 0xffffffff00000000u64;
    (fold_bits(d,x as int,lo as int,64) as u64,fold_bits(d,x as int,hi as int,64) as u64)
}

pub proof fn parts_value(target:Seq<u8>,mmb:Seq<u8>,n:usize,x:u64,y:u64)
    requires crate::checked(target,mmb,n),established(crate::GENESIS@),
    ensures ({
        let (a,b)=parts(target,mmb,n,x,y);
        let m=18446744073709551616int;
        &&& a as int==(x as int*(y & 0xffffffffu64) as int)%m
        &&& b as int==(x as int*(y & 0xffffffff00000000u64) as int)%m
        &&& (a as int+b as int)%m==(x as int*y as int)%m
    }),
{
    recover_target(target,mmb,n);
    let t=checked_target(target,mmb,n);
    let d=definitions(t);
    recover(t,mmb,d);
    let lo=y & 0xffffffffu64;
    let hi=y & 0xffffffff00000000u64;
    assert(radix(64)==18446744073709551616) by(compute_only);
    fold_value(d,x as int,lo as int,64);
    fold_value(d,x as int,hi as int,64);
    assert(y as int==lo as int+hi as int) by(bit_vector)
        requires lo==y & 0xffffffffu64,hi==y & 0xffffffff00000000u64;
    lemma_mul_is_distributive_add(x as int,lo as int,hi as int);
    lemma_add_mod_noop(x as int*lo as int,x as int*hi as int,18446744073709551616int);
}

pub proof fn product_from_checked(target:Seq<u8>,mmb:Seq<u8>,n:usize,u:Expected,k:int,x:u64,y:u64,r:Word)
    requires crate::checked(target,mmb,n),established(crate::GENESIS@),
        canonical_text(u),u.source.0@==target,
        request(u,k,r.left,r.right,false,r),
        (r.left,r.right)==parts(target,mmb,n,x,y),
    ensures n==u.rows@.len(),result(r),r==canonical(r.left,r.right,false),
        r.value as int==(x as int*y as int)%18446744073709551616int,
{
    parts_value(target,mmb,n,x,y);
    from_checked(target,mmb,n,u,k,r.left,r.right,false,r);
}

}
