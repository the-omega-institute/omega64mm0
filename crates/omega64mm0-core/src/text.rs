//! Canonical byte spelling of one selector expression, using the same
//! application handles as the stripped proof. No expansion into a string.
use crate::conversion::{arity, word, App, VAR};
use crate::machine::State;
use crate::reader::Cursor;
use crate::unify::{prepend, LIMIT, MATCH};
use crate::Node;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type Check<T> = Result<T, &'static str>;

pub const SELECTORS: &[u8; 25993] = include_bytes!("../../../spec/selectors.mm0");

// Expose the literal bytes of the three primitive names to the proof.
const OK: [u8; 2] = [b'o', b'k'];
const BAD: [u8; 3] = [b'b', b'a', b'd'];
const BOARD: [u8; 5] = [b'b', b'o', b'a', b'r', b'd'];

/// Auxiliary conversions precede the output theorem for each source row.
#[derive(Clone, Copy)]
pub enum Aux {
    Link(usize, usize),
    Calc(usize, usize, u64, u64, bool),
}

#[derive(Clone, Copy)]
pub struct Expected<'a> {
    pub source: Cursor<'a>,
    pub names: &'a [Cursor<'a>],
    pub bodies: &'a [Cursor<'a>],
    pub rows: &'a [Cursor<'a>],
    pub graph: &'a [Node],
    pub goals: &'a [crate::Goal],
    pub aux: &'a [Aux],
    pub hyp: Cursor<'a>,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn spelling(i:usize,vars:usize)->Seq<u8> {
    if vars==2 {
        if i==0 {seq![102u8]} else {seq![116u8]}
    } else if i<10 {
        seq![98u8,(48+i) as u8]
    } else {
        seq![98u8,(48+i/10) as u8,(48+i%10) as u8]
    }
}

spec fn followed(b:Seq<u8>,token:Seq<u8>,tail:Seq<usize>,rest:Seq<u8>)->bool{
    b==token + (if tail.len()==0 {rest} else {seq![32u8]+rest})
}

// The pending list is in reading order. VAR in the list closes a group,
// while VAR in the arena identifies a formal parameter.
spec fn token(a:Seq<App>,names:Seq<Cursor>,vars:usize,b:Seq<u8>,todo:Seq<usize>,
    rest:Seq<u8>,tail:Seq<usize>)->bool {
    let i=todo[0];
    let more=todo.skip(1);
    &&& todo.len()>0 && rest.len()<b.len()
    &&& if i==VAR {
        tail==more && followed(b,seq![41u8],tail,rest)
    }else if i>=a.len(){
        false
    }else{
        let x=a[i as int];
        let args=x.args@;
        if x.id==VAR {
            i<vars<=64 && args.len()==0 && tail==more && followed(b,spelling(i,vars),tail,rest)
        }else if x.id>=names.len(){
            false
        }else{
            let name=names[x.id as int].0@;
            &&& name.len()>0
            &&& if args.len()==0 {
                tail==more && followed(b,name,tail,rest)
            } else {
                &&& forall |j:int| 0<=j<args.len() ==> args[j]<i
                &&& tail==args+seq![VAR]+more
                &&& followed(b,seq![40u8,32u8]+name,tail,rest)
            }
        }
    }
}

pub closed spec fn spells(a:Seq<App>,names:Seq<Cursor>,vars:usize,b:Seq<u8>,todo:Seq<usize>)->bool
    decreases b.len(),
{
    if todo.len()==0 {b.len()==0} else {
        exists |rest:Seq<u8>,tail:Seq<usize>|
            rest.len()<b.len() && #[trigger] token(a,names,vars,b,todo,rest,tail)
                && spells(a,names,vars,rest,tail)
    }
}

proof fn join(a:Seq<App>,names:Seq<Cursor>,vars:usize,b:Seq<u8>,todo:Seq<usize>,
    rest:Seq<u8>,tail:Seq<usize>)
    requires token(a,names,vars,b,todo,rest,tail),
    ensures spells(a,names,vars,rest,tail) ==> spells(a,names,vars,b,todo),
{
    if spells(a,names,vars,rest,tail) {
        assert(exists |r:Seq<u8>,t:Seq<usize>| r.len()<b.len()
            && #[trigger] token(a,names,vars,b,todo,r,t) && spells(a,names,vars,r,t));
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> old(b).0@==expected@+final(b).0@,
))]
pub(crate) fn eat(b: &mut Cursor, expected: &[u8]) -> Check<()> {
    if b.0.len() < expected.len() {
        return Err(MATCH);
    }
    let bytes = b.take(expected.len())?;
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j<=expected.len(),bytes.len()==expected.len(),
            forall |k:int| 0<=k<j ==> #[trigger] bytes@[k]==expected@[k],
        decreases expected.len()-j,
    ))]
    while j < expected.len() {
        if bytes[j] != expected[j] {
            return Err(MATCH);
        }
        j += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(bytes@,expected@));
        assert(ext_equal(old(b).0@,expected@+b.0@));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> i<vars<=64 && old(b).0@==spelling(i,vars)+final(b).0@,
))]
fn variable(b: &mut Cursor, i: usize, vars: usize) -> Check<()> {
    if vars > 64 || i >= vars {
        return Err(MATCH);
    }
    if vars == 2 {
        if i == 0 {
            eat(b, &[b'f'])
        } else {
            eat(b, &[b't'])
        }
    } else if i < 10 {
        eat(b, &[b'b', b'0' + i as u8])
    } else {
        eat(b, &[b'b', b'0' + (i / 10) as u8, b'0' + (i % 10) as u8])
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first<old(work).len(),
    ensures r.is_ok() ==> r.unwrap()<=final(work).len() && final(b).0@.len()<old(b).0@.len()
        && (spells(a@,names@,vars,final(b).0@,final(work)@.skip(r.unwrap() as int))
            ==> spells(a@,names@,vars,old(b).0@,old(work)@.skip(first as int))),
))]
fn step(
    a: &[App],
    names: &[Cursor],
    vars: usize,
    b: &mut Cursor,
    work: &mut [usize],
    first: usize,
) -> Check<usize> {
    let i = work[first];
    let mut next = first + 1;
    if i == VAR {
        eat(b, &[b')'])?;
    } else {
        if i >= a.len() {
            return Err(MATCH);
        }
        let x = &a[i];
        if x.id == VAR {
            if !x.args.is_empty() {
                return Err(MATCH);
            }
            variable(b, i, vars)?;
        } else {
            if x.id >= names.len() || names[x.id].0.is_empty() {
                return Err(MATCH);
            }
            if !x.args.is_empty() {
                eat(b, &[b'(', b' '])?;
                let mut j = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant j<=x.args.len(),forall |k:int| 0<=k<j ==> x.args@[k]<i,
                    decreases x.args.len()-j,
                ))]
                while j < x.args.len() {
                    if x.args[j] >= i {
                        return Err(MATCH);
                    }
                    j += 1;
                }
                work[first] = VAR;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(ext_equal(work@.skip(first as int),seq![VAR]+old(work)@.skip(first+1)));
                }
                next = prepend(work, 0, first, &x.args)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(ext_equal(work@.skip(next as int),x.args@+seq![VAR]+old(work)@.skip(first+1)));
                }
            }
            eat(b, names[x.id].0)?;
        }
    }
    if next < work.len() {
        eat(b, &[b' '])?;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let todo=old(work)@.skip(first as int);
        let tail=work@.skip(next as int);
        assert(ext_equal(todo.skip(1),old(work)@.skip(first+1)));
        let rest=if tail.len()==0 {b.0@} else {seq![32u8]+b.0@};
        assert(i==todo[0]);
        if i==VAR {
            assert(old(b).0@==seq![41u8]+rest);
        }else if a@[i as int].id==VAR {
            assert(old(b).0@==spelling(i,vars)+rest);
        }else{
            let x=a@[i as int];
            let name=names@[x.id as int].0@;
            if x.args@.len()==0 {
                assert(old(b).0@==name+rest);
            } else {
                assert(old(b).0@==seq![40u8,32u8]+(name+rest));
                assert(ext_equal(old(b).0@,seq![40u8,32u8]+name+rest));
                assert(tail==x.args@+seq![VAR]+todo.skip(1));
            }
        }
        join(a@,names@,vars,old(b).0@,todo,b.0@,tail);
    }
    Ok(next)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> root<a.len() && spells(a@,names@,vars,input.0@,seq![root]),
))]
pub fn matches(
    a: &[App],
    root: usize,
    input: Cursor,
    names: &[Cursor],
    vars: usize,
    work: &mut [usize],
) -> Check<()> {
    if root >= a.len() || root == VAR {
        return Err(MATCH);
    }
    if work.is_empty() {
        return Err(LIMIT);
    }
    let mut first = work.len() - 1;
    work[first] = root;
    let mut b = input;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(work@.skip(first as int),seq![root]));}
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant first<=work.len(),root<a.len(),
            spells(a@,names@,vars,b.0@,work@.skip(first as int))
                ==> spells(a@,names@,vars,input.0@,seq![root]),
        decreases b.0.len(),
    ))]
    while first < work.len() {
        first = step(a, names, vars, &mut b, work, first)?;
    }
    if !b.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(spells(a@,names@,vars,b.0@,work@.skip(first as int)));}
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn corresponds(t:Expected,i:usize,thm:bool,st:State,e:usize,vars:usize)->bool{
    let a=st.arena@;
    let nt=t.names@.len() as int;
    if thm {
        &&& nt<=i<nt+t.rows@.len() && vars==0 && st.hyp.is_some()
        &&& spells(a,t.names@,0,t.hyp.0@,seq![st.hyp.unwrap()])
        &&& spells(a,t.names@,0,t.rows@[i-nt].0@,seq![e])
        &&& crate::witness::wired(t,i-nt,a,e as int)
    }else{
        &&& 3<=i<nt && i-3<t.bodies@.len() && st.hyp.is_none()
        &&& spells(a,t.names@,vars,t.bodies@[i-3].0@,seq![e])
    }
}

pub(crate) proof fn result_spelling(t:Expected,i:usize,thm:bool,st:State,e:usize,n:usize)
    requires corresponds(t,i,thm,st,e,n),
    ensures if thm {
        &&& t.names@.len()<=i<t.names@.len()+t.rows@.len()
        &&& spells(st.arena@,t.names@,0,t.rows@[i-t.names@.len()].0@,seq![e])
    } else {
        &&& 3<=i<t.names@.len() && i-3<t.bodies@.len()
        &&& spells(st.arena@,t.names@,n,t.bodies@[i-3].0@,seq![e])
    },
{}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r==unused(id,k),
))]
fn unused_formal(id: usize, k: usize) -> bool {
    (id == 3 && k != 0)
        || (id == 4 && k != 1)
        || (id >= 25 && id < 89 && k != 8 * ((id - 25) % 8) + (id - 25) / 8)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 2<=id<usize::MAX,
    ensures r.is_ok() ==> old(b).0@==formals(id,crate::machine::arity(id) as usize,crate::machine::arity(id))+final(b).0@,
))]
fn parameters(b: &mut Cursor, id: usize) -> Check<()> {
    let n = arity(id, usize::MAX).ok_or(MATCH)?;
    eat(b, &[b'('])?;
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k<=n<=64,n==crate::machine::arity(id),
            old(b).0@==formals(id,n,k as int)+b.0@,
        decreases n-k,
    ))]
    while k < n {
        if k != 0 {
            eat(b, &[b' '])?;
        }
        if unused_formal(id, k) {
            eat(b, &[b'_'])?;
        }
        variable(b, k, n)?;
        #[cfg(verus_keep_ghost)]
        proof! {assert(ext_equal(old(b).0@,formals(id,n,k+1)+b.0@));}
        k += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 3<=id<usize::MAX,
    ensures r.is_ok() ==> old(b).0@==signature(id)+final(b).0@,
))]
fn definition(b: &mut Cursor, id: usize) -> Check<()> {
    parameters(b, id)?;
    eat(
        b,
        &[
            b':', b' ', b'b', b'i', b't', b')', b':', b' ', b'b', b'i', b't', b' ', b'=', b' ',
        ],
    )?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(b).0@,signature(id)+b.0@));}
    Ok(())
}

impl Expected<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> exists |name:Seq<u8>| #[trigger] named(*self,j as int,name)
            && old(b).0@==name+final(b).0@,
    ))]
    fn theorem(&self, b: &mut Cursor, j: usize) -> Check<()> {
        let g = self.graph;
        if j < self.aux.len() {
            match self.aux[j] {
                Aux::Link(i, k) => {
                    link_name(b, g, i, k)?;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let n=g@[i as int];
                        let src=if k==0 {n.x} else if k==1 {n.y} else {n.z};
                        assert(named(*self,j as int,link(i,k,src)));
                    }
                }
                Aux::Calc(i, index, a, y, sub) => {
                    if i >= g.len() {
                        return Err(MATCH);
                    }
                    calc_name(b, i, index, a, y, sub)?;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let v=if sub {(a-y+0x10000000000000000)%0x10000000000000000}
                            else {(a+y)%0x10000000000000000};
                        assert(named(*self,j as int,calc(i,index,a,y,sub,v as u64)));
                    }
                }
            }
        } else {
            let i = j - self.aux.len();
            if i >= g.len() {
                return Err(MATCH);
            }
            output_name(b, i, g[i])?;
            #[cfg(verus_keep_ghost)]
            proof! {assert(named(*self,j as int,output(i,g@[i as int])));}
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.bodies@.len()+3==self.names@.len()<=usize::MAX,
        ensures r.is_ok() ==> field(*self,i as int,r.unwrap()@) && old(b).0@==r.unwrap()@+final(b).0@,
    ))]
    fn label<'a>(&self, b: &mut Cursor<'a>, i: usize) -> Check<&'a [u8]> {
        let input = b.0;
        let n = self.bodies.len();
        if i < n {
            definition(b, i + 3)?;
            #[cfg(verus_keep_ghost)]
            proof! {assert(field(*self,i as int,signature((i+3) as usize)));}
        } else {
            self.theorem(b, i - n)?;
            #[cfg(verus_keep_ghost)]
            let before = *b;
            eat(b, &[b':', b' '])?;
            #[cfg(verus_keep_ghost)]
            proof! {
                let name=choose |m:Seq<u8>| #[trigger] named(*self,i-n,m) && input@==m+before.0@;
                assert(ext_equal(input@,(name+seq![58u8,32u8])+b.0@));
                theorem_group(*self,i-n,name);
                assert(field(*self,i as int,name+seq![58u8,32u8]));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(exists |x:Seq<u8>| #[trigger] field(*self,i as int,x) && input@==x+b.0@);
            let x=choose |x:Seq<u8>| #[trigger] field(*self,i as int,x) && input@==x+b.0@;
            assert(ext_equal(input@.take(input@.len()-b.0@.len()),x));
        }
        let mut prefix = Cursor(input);
        prefix.take(input.len() - b.0.len())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> corresponds(*self,i,thm,*st,e,vars),
    ))]
    pub fn compare(
        &self,
        i: usize,
        thm: bool,
        st: &State,
        e: usize,
        vars: usize,
        work: &mut [usize],
    ) -> Check<()> {
        let nt = self.names.len();
        if thm {
            if i < nt || i - nt >= self.rows.len() || vars != 0 {
                return Err(MATCH);
            }
            matches(
                &st.arena,
                st.hyp.ok_or(MATCH)?,
                self.hyp,
                self.names,
                0,
                work,
            )?;
            matches(&st.arena, e, self.rows[i - nt], self.names, 0, work)?;
            crate::witness::columns(*self, i - nt, &st.arena, e)
        } else {
            if i < 3 || i >= nt || i - 3 >= self.bodies.len() || st.hyp.is_some() {
                return Err(MATCH);
            }
            matches(&st.arena, e, self.bodies[i - 3], self.names, vars, work)
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn decimal(x:u64)->Seq<u8>
    decreases x,
{
    let d=seq![(48+x%10) as u8];
    if x<10 {d} else {decimal((x/10) as u64)+d}
}

spec fn output(i:usize,n:Node)->Seq<u8> {
    b"row"@+(
        decimal(i as u64)+(
        seq![111u8,112u8]+(
        decimal(n.op)+(
        seq![114u8,101u8,102u8]+(
        decimal(n.refs)+(
        seq![120u8]+(
        decimal(n.x)+(
        seq![121u8]+(
        decimal(n.y)+(
        seq![122u8]+(
        decimal(n.z))))))))))))
}

spec fn link(i:usize,k:usize,src:u64)->Seq<u8> {
    b"link"@+(decimal(i as u64)+(seq![115u8]+(decimal(k as u64)
        +(seq![114u8]+decimal(src)))))
}

spec fn calc(i:usize,j:usize,a:u64,b:u64,sub:bool,v:u64)->Seq<u8> {
    b"calc"@+(
        decimal(i as u64)+(
        seq![110u8]+(
        decimal(j as u64)+(
        (if sub {seq![115u8,117u8,98u8]} else {seq![97u8,100u8,100u8]})+(
        seq![120u8]+(
        decimal(a)+(
        seq![121u8]+(
        decimal(b)+(
        seq![118u8]+(
        decimal(v)))))))))))
}

spec fn auxiliary(g:Seq<Node>,x:Aux,name:Seq<u8>)->bool {
    match x {
        Aux::Link(i,k)=>{
            let n=g[i as int];
            let src=if k==0 {n.x} else if k==1 {n.y} else {n.z};
            i<g.len() && k<3 && (n.refs>>k)&1==1 && src<i && name==link(i,k,src)
        },
        Aux::Calc(i,j,a,b,sub)=>{
            let v=if sub {(a-b+0x10000000000000000)%0x10000000000000000}
                else {(a+b)%0x10000000000000000};
            i<g.len() && name==calc(i,j,a,b,sub,v as u64)
        },
    }
}

spec fn named(t:Expected,j:int,name:Seq<u8>)->bool {
    let i=j-t.aux@.len();
    if i<0 {0<=j && auxiliary(t.graph@,t.aux@[j],name)}
    else {i<t.graph@.len() && name==output(i as usize,t.graph@[i])}
}

// Term numbers 3 and 4 select f and t. Transpose terms 25..89 use
// exactly one formal. Unused formals have an underscore in MM0.
spec fn unused(id:usize,k:usize)->bool {
    if id==3 {k!=0} else if id==4 {k!=1}
    else {25<=id<89 && k!=8*((id-25)%8)+(id-25)/8}
}

spec fn formals(id:usize,n:usize,k:int)->Seq<u8>
    decreases k,
{
    if k<=0 {seq![40u8]} else {
        formals(id,n,k-1)+(if k==1 {seq![]} else {seq![32u8]})
            +(if unused(id,(k-1) as usize) {seq![95u8]} else {seq![]})
            +spelling((k-1) as usize,n)
    }
}

spec fn signature(id:usize)->Seq<u8> {
    let n=crate::machine::arity(id);
    formals(id,n as usize,n)+seq![58u8,32u8,98u8,105u8,116u8,41u8,58u8,32u8,98u8,105u8,116u8,32u8,61u8,32u8]
}

spec fn theorem_prefix(s:Seq<u8>)->bool {
    ||| s.len()>=3 && s.take(3)==b"row"@
    ||| s.len()>=4 && (s.take(4)==b"link"@ || s.take(4)==b"calc"@)
}
proof fn theorem_group(t:Expected,j:int,name:Seq<u8>)
    requires named(t,j,name),
    ensures theorem_prefix(name),
{
    if j<t.aux@.len() {
        match t.aux@[j] {
            Aux::Link(..)=>{assert(ext_equal(name.take(4),b"link"@));},
            Aux::Calc(..)=>{assert(ext_equal(name.take(4),b"calc"@));},
        }
    } else {
        assert(ext_equal(name.take(3),b"row"@));
    }
}
spec fn field(t:Expected,i:int,label:Seq<u8>)->bool {
    let j=i-t.bodies@.len();
    if j<0 {label==signature((i+3) as usize)}
    else {exists |name:Seq<u8>| #[trigger] named(t,j,name) && theorem_prefix(name) && label==name+seq![58u8,32u8]}
}

spec fn interior(x:Seq<u8>)->Seq<u8> {
    if x.len()>=5 && x[0]==40 {x.subrange(2,x.len()-2)} else {x}
}
spec fn start(t:Expected,i:int)->Seq<u8> {
    if i<t.bodies@.len() {
        seq![100u8,101u8,102u8,32u8]+t.names@[i+3].0@+seq![32u8]
    } else {
        seq![116u8,104u8,101u8,111u8,114u8,101u8,109u8,32u8]
    }
}
spec fn content(t:Expected,i:int)->Seq<u8> {
    if i<t.bodies@.len() {interior(t.bodies@[i].0@)}
    else {interior(t.hyp.0@)+seq![32u8,36u8,32u8,62u8,32u8,36u8,32u8]
        +interior(t.rows@[i-t.bodies@.len()].0@)}
}
spec fn plain(s:Seq<u8>)->bool {
    &&& s.len()>0
    &&& forall |i:int| 0<=i<s.len() ==> 32<=#[trigger] s[i]<=126 && s[i]!=36 && s[i]!=59
}
spec fn separate(t:Expected,i:int)->bool {
    if i<t.bodies@.len() {plain(t.bodies@[i].0@)}
    else {plain(t.hyp.0@) && plain(t.rows@[i-t.bodies@.len()].0@)}
}
spec fn line(t:Expected,i:int,b:Seq<u8>,label:Seq<u8>,rest:Seq<u8>)->bool {
    &&& field(t,i,label) && separate(t,i)
    &&& i==125 ==> rest.len()+SELECTORS@.len()==t.source.0@.len()
    &&& b==start(t,i)+(label+(seq![36u8,32u8]+(content(t,i)+(seq![32u8,36u8,59u8,10u8]+rest))))
}
spec fn lines(t:Expected,i:int,b:Seq<u8>)->bool
    decreases t.bodies@.len()+t.rows@.len()-i,
{
    if i>=t.bodies@.len()+t.rows@.len() {b.len()==0}
    else {exists |label:Seq<u8>,rest:Seq<u8>| #[trigger] line(t,i,b,label,rest) && lines(t,i+1,rest)}
}
spec fn preamble()->Seq<u8> {
    b"provable sort prop;\nsort bit;\nterm ok: bit;\nterm bad: bit;\nterm board "@
        +formals(2,64,64)+b": bit): prop;\n"@
}
spec fn primitives(names:Seq<Cursor>)->bool {
    &&& names.len()>=3
    &&& names[0].0@==OK@
    &&& names[1].0@==BAD@
    &&& names[2].0@==BOARD@
}
spec fn letter(c:u8)->bool {
    65<=c<=90 || 97<=c<=122
}
spec fn identifier(s:Seq<u8>)->bool {
    &&& s.len()>0 && letter(s[0])
    &&& forall |j:int| 1<=j<s.len() ==> letter(#[trigger] s[j]) || 48<=s[j]<=57
    &&& s!=OK@ && s!=BAD@ && s!=BOARD@ && s!=b"prop"@ && s!=b"bit"@
    &&& s!=b"f"@ && s!=b"t"@
    &&& !theorem_prefix(s)
    &&& s[0]==98 ==> exists |j:int| 1<=j<s.len() && letter(#[trigger] s[j])
}
// The witness is an untrusted list of term IDs in byte order.
spec fn first_difference(a:Seq<u8>,b:Seq<u8>,k:int)->bool {
    &&& 0<=k<=a.len() && k<b.len()
    &&& forall |i:int| 0<=i<k ==> #[trigger] a[i]==b[i]
    &&& k==a.len() || a[k]<b[k]
}
spec fn before(a:Seq<u8>,b:Seq<u8>)->bool {
    exists |k:int| first_difference(a,b,k)
}
proof fn transitive(a:Seq<u8>,b:Seq<u8>,c:Seq<u8>)
    requires before(a,b),before(b,c),
    ensures before(a,c),
{
    let i=choose |i:int| first_difference(a,b,i);
    let j=choose |j:int| first_difference(b,c,j);
    let k=if i<=j {i} else {j};
    assert forall |h:int| 0<=h<k implies #[trigger] a[h]==c[h] by {
        assert(a[h]==b[h] && b[h]==c[h]);
    }
    assert(first_difference(a,c,k));
}
spec fn ordered(n:Seq<Cursor>,o:Seq<usize>,k:int)->bool {
    &&& 0<=k<=o.len()
    &&& forall |i:int| 0<=i<k ==> #[trigger] o[i]<n.len()
    &&& forall |i:int| 0<i<k ==> #[trigger] before(n[o[i-1] as int].0@,n[o[i] as int].0@)
}
proof fn different(n:Seq<Cursor>,o:Seq<usize>,i:int,j:int)
    requires ordered(n,o,o.len() as int),0<=i<j<o.len(),
    ensures before(n[o[i] as int].0@,n[o[j] as int].0@),
        n[o[i] as int].0@!=n[o[j] as int].0@,
    decreases j-i,
{
    let a=n[o[i] as int].0@;
    let b=n[o[j-1] as int].0@;
    let c=n[o[j] as int].0@;
    assert(before(b,c));
    if i<j-1 {
        different(n,o,i,j-1);
        transitive(a,b,c);
    }
    let k=choose |k:int| first_difference(a,c,k);
}
pub open spec fn unique_names(n:Seq<Cursor>)->bool {
    forall |i:int,j:int| 0<=i<j<n.len() ==> #[trigger] n[i].0@!=#[trigger] n[j].0@
}
proof fn complete_order(n:Seq<Cursor>,o:Seq<usize>)
    requires ordered(n,o,o.len() as int),o.len()==n.len()<=usize::MAX,
    ensures unique_names(n),
{
    assert forall |i:int,j:int| 0<=i<o.len() && 0<=j<o.len() && i!=j implies
        #[trigger] o[i]!=#[trigger] o[j] by {
        if i<j { different(n,o,i,j); } else { different(n,o,j,i); }
    }
    o.unique_seq_to_set();
    o.to_set_ensures();
    let end=n.len() as usize;
    let ids=Set::<usize>::range(0,end);
    vstd::set_lib::range_set_properties(0usize,end);
    assert forall |x:usize| #[trigger] o.to_set().contains(x) implies ids.contains(x) by {
        let j=choose |j:int| 0<=j<o.len() && o[j]==x;
    }
    vstd::set_lib::lemma_subset_equality(o.to_set(),ids);
    assert forall |i:int,j:int| 0<=i<j<n.len() implies
        #[trigger] n[i].0@!=#[trigger] n[j].0@ by {
        assert(ids.contains(i as usize) && ids.contains(j as usize));
        assert(o.contains(i as usize) && o.contains(j as usize));
        let u=choose |u:int| 0<=u<o.len() && o[u]==i;
        let v=choose |v:int| 0<=v<o.len() && o[v]==j;
        if u<v { different(n,o,u,v); } else { different(n,o,v,u); }
    }
}
spec fn premise(k:int)->Seq<u8>
    decreases k,
{
    if k<=0 {seq![40u8,32u8]+BOARD@} else {premise(k-1)+seq![32u8]+OK@}
}

proof fn next_ok(k:int,n:int)
    requires 0<=k<n,
    ensures premise(k).len()+3<=premise(n).len(),
        premise(n)[premise(k).len() as int+1]==111u8,
    decreases n-k,
{
    assert(OK@[0]==111u8);
    assert(premise(n)==premise(n-1)+seq![32u8]+OK@);
    if k+1<n {next_ok(k,n-1);}
}

// Follow the pending arguments of the actual hypothesis. Its next token
// starts with 'o', excluding both a parenthesized application and bad.
proof fn premise_bits(a:Seq<App>,names:Seq<Cursor>,xs:Seq<usize>,b:Seq<u8>,k:int)
    requires primitives(names), crate::machine::formed(a,names.len() as int,0),
        0<=k<=64, xs.len()+k==64,
        forall |j:int| 0<=j<xs.len() ==> #[trigger] xs[j]<a.len(),
        premise(k)+seq![32u8]+b==premise(64)+seq![32u8,41u8],
        spells(a,names,0,b,xs+seq![VAR]),
    ensures forall |j:int| 0<=j<xs.len() ==> a[#[trigger] xs[j] as int].id==0,
    decreases 64-k,
{
    if k==64 {return;}
    let todo=xs+seq![VAR];
    let (rest,tail)=choose |r:Seq<u8>,t:Seq<usize>| r.len()<b.len()
        && #[trigger] token(a,names,0,b,todo,r,t) && spells(a,names,0,r,t);
    let i=xs[0];
    assert(todo[0]==i && i<a.len());
    next_ok(k,64);
    assert((premise(k)+seq![32u8]+b)[premise(k).len() as int+1]==111u8);
    assert(b[0]==111u8);
    assert(a[i as int].args@.len()==0);
    assert(BAD@[0]==98u8);
    assert(a[i as int].id==0);
    assert(ext_equal(tail,xs.skip(1)+seq![VAR]));
    assert(ext_equal(premise(k+1)+seq![32u8]+rest,premise(k)+seq![32u8]+b));
    premise_bits(a,names,xs.skip(1),rest,k+1);
    assert forall |j:int| 0<=j<xs.len() implies a[#[trigger] xs[j] as int].id==0 by {
        if j>0 {assert(xs.skip(1)[j-1]==xs[j]);}
    }
}

pub(crate) proof fn premise_shape(t:Expected,i:usize,st:State,e:usize)
    requires source(t), corresponds(t,i,true,st,e,0),
        crate::machine::formed(st.arena@,t.names@.len() as int,0),
        crate::machine::finished(st,true,e),
    ensures ({
        let a=st.arena@;
        let h=st.hyp.unwrap();
        &&& spells(a,t.names@,0,t.hyp.0@,seq![h])
        &&& crate::witness::wired(t,i-t.names@.len(),a,e as int)
        &&& forall |w:int| 0<=w<64 ==> ({
            let x=#[trigger] a[h as int].args@[w];
            x<h && a[x as int].id==0 && a[x as int].args@.len()==0
        })
    }),
{
    let a=st.arena@;
    let h=st.hyp.unwrap();
    let xs=a[h as int].args@;
    let b=t.hyp.0@;
    assert(xs.len()==64);
    let (rest,tail)=choose |r:Seq<u8>,v:Seq<usize>| r.len()<b.len()
        && #[trigger] token(a,t.names@,0,b,seq![h],r,v) && spells(a,t.names@,0,r,v);
    assert(ext_equal(tail,xs+seq![VAR]));
    assert(ext_equal(premise(0)+seq![32u8]+rest,b));
    premise_bits(a,t.names@,xs,rest,0);
}

pub open spec fn fixed(t:Expected)->bool {
    &&& t.names@.len()>=129
    &&& t.source.0@.len()>=SELECTORS@.len()
    &&& t.source.0@.take(SELECTORS@.len() as int)==SELECTORS@
}
pub closed spec fn source(t:Expected)->bool {
    let src=t.source.0@;
    let n=preamble().len() as int;
    &&& fixed(t)
    &&& crate::witness::schedule(t)
    &&& crate::board::generated(t)
    &&& t.graph@.len()>0 && t.rows@.len()==t.aux@.len()+t.graph@.len()
    &&& primitives(t.names@) && t.hyp.0@==premise(64)+seq![32u8,41u8]
    &&& unique_names(t.names@)
    &&& forall |j:int| 3<=j<t.names@.len() ==> identifier(#[trigger] t.names@[j].0@)
    &&& n<=src.len() && src.take(n)==preamble()
    &&& lines(t,0,src.skip(n))
}
pub(crate) proof fn nonempty(t:Expected)
    requires source(t),
    ensures t.graph@.len()>0,
{}

pub(crate) proof fn output_index(t:Expected,i:usize)
    requires source(t), i<t.graph@.len(),
    ensures t.aux@.len()+i<t.rows@.len(),
{}

pub(crate) proof fn output_meaning(t:Expected,i:usize,j:usize,st:State,e:usize,n:usize)
    requires source(t), i<t.graph@.len(), j==t.names@.len()+t.aux@.len()+i,
        corresponds(t,j,true,st,e,n),
    ensures crate::witness::judgment(t,i as int),
{
    crate::witness::meaning(t,i,st.arena@,e as int);
}

proof fn add_line(t:Expected,i:int,b:Seq<u8>,label:Seq<u8>,rest:Seq<u8>)
    requires i<t.bodies@.len()+t.rows@.len(),line(t,i,b,label,rest),
    ensures lines(t,i+1,rest) ==> lines(t,i,b),
{
    if lines(t,i+1,rest) {
        assert(exists |l:Seq<u8>,r:Seq<u8>| #[trigger] line(t,i,b,l,r) && lines(t,i+1,r));
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> old(b).0@==decimal(x)+final(b).0@,
))]
pub(crate) fn number(b: &mut Cursor, x: u64) -> Check<()> {
    let mut n = 0;
    let mut v = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant n<=b.0.len(),n>0 ==> b.0@.take(n as int)==decimal(v),n==0 ==> v==0,
        decreases b.0.len()-n,
    ))]
    while n < b.0.len() {
        let c = b.0[n];
        if c < b'0' || c > b'9' {
            break;
        }
        let d = (c - b'0') as u64;
        if (v == 0 && n != 0) || v > (u64::MAX - d) / 10 {
            return Err(MATCH);
        }
        let next = v * 10 + d;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(next/10==v && next%10==d);
            assert(ext_equal(b.0@.take(n+1),b.0@.take(n as int)+seq![c]));
            assert(b.0@.take(n+1)==decimal(next));
        }
        v = next;
        n += 1;
    }
    if n == 0 || v != x {
        return Err(MATCH);
    }
    b.take(n)?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(b).0@,decimal(x)+b.0@));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> old(b).0@==output(i,n)+final(b).0@,
))]
fn output_name(b: &mut Cursor, i: usize, n: Node) -> Check<()> {
    eat(b, b"row")?;
    number(b, i as u64)?;
    eat(b, &[b'o', b'p'])?;
    number(b, n.op)?;
    eat(b, &[b'r', b'e', b'f'])?;
    number(b, n.refs)?;
    eat(b, &[b'x'])?;
    number(b, n.x)?;
    eat(b, &[b'y'])?;
    number(b, n.y)?;
    eat(b, &[b'z'])?;
    number(b, n.z)?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(b).0@,output(i,n)+b.0@));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> i<g.len() && k<3 && (g@[i as int].refs>>k)&1==1
        && ({let n=g@[i as int]; let src=if k==0 {n.x} else if k==1 {n.y} else {n.z};
            src<i && old(b).0@==link(i,k,src)+final(b).0@}),
))]
fn link_name(b: &mut Cursor, g: &[Node], i: usize, k: usize) -> Check<()> {
    if i >= g.len() || k >= 3 || (g[i].refs >> k) & 1 != 1 {
        return Err(MATCH);
    }
    let n = g[i];
    let src = if k == 0 {
        n.x
    } else if k == 1 {
        n.y
    } else {
        n.z
    };
    if src >= i as u64 {
        return Err(MATCH);
    }
    eat(b, b"link")?;
    number(b, i as u64)?;
    eat(b, &[b's'])?;
    number(b, k as u64)?;
    eat(b, &[b'r'])?;
    number(b, src)?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(b).0@,link(i,k,src)+b.0@));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(v =>
    ensures v==if sub {(a-y+0x10000000000000000)%0x10000000000000000}
        else {(a+y)%0x10000000000000000},
))]
fn residue(a: u64, y: u64, sub: bool) -> u64 {
    let s = word(a, y, sub);
    #[cfg(verus_keep_ghost)]
    proof! {
        if s.overflow {
            if sub {assert(s.value==a-y+0x10000000000000000);}
            else {assert(s.value==a+y-0x10000000000000000);}
        }
    }
    s.value
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> ({
        let v=if sub {(a-y+0x10000000000000000)%0x10000000000000000}
            else {(a+y)%0x10000000000000000};
        old(b).0@==calc(i,j,a,y,sub,v as u64)+final(b).0@
    }),
))]
fn calc_name(b: &mut Cursor, i: usize, j: usize, a: u64, y: u64, sub: bool) -> Check<()> {
    let v = residue(a, y, sub);
    eat(b, b"calc")?;
    number(b, i as u64)?;
    eat(b, &[b'n'])?;
    number(b, j as u64)?;
    if sub {
        eat(b, &[b's', b'u', b'b'])?;
    } else {
        eat(b, &[b'a', b'd', b'd'])?;
    }
    eat(b, &[b'x'])?;
    number(b, a)?;
    eat(b, &[b'y'])?;
    number(b, y)?;
    eat(b, &[b'v'])?;
    number(b, v)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(old(b).0@,calc(i,j,a,y,sub,v)+b.0@));
    }
    Ok(())
}

// Parentheses surrounding a whole application are internal to the target
// table. The outer pair disappears between the two MM0 dollar delimiters.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> plain(x.0@) && old(b).0@==interior(x.0@)+final(b).0@,
))]
fn expression(b: &mut Cursor, x: Cursor) -> Check<()> {
    let n = x.0.len();
    if n == 0 {
        return Err(MATCH);
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0<n==x.0.len(),j<=n,
            forall |i:int| 0<=i<j ==> 32<=#[trigger] x.0@[i]<=126 && x.0@[i]!=36 && x.0@[i]!=59,
        decreases n-j,
    ))]
    while j < n {
        let c = x.0[j];
        if c < 32 || c > 126 || c == b'$' || c == b';' {
            return Err(MATCH);
        }
        j += 1;
    }
    if n >= 5 && x.0[0] == b'(' {
        if x.0[1] != b' ' || x.0[n - 2] != b' ' || x.0[n - 1] != b')' {
            return Err(MATCH);
        }
        let mut c = x;
        c.take(2)?;
        let data = c.take(n - 4)?;
        #[cfg(verus_keep_ghost)]
        proof! {assert(ext_equal(data@,x.0@.subrange(2,n-2)));}
        eat(b, data)
    } else {
        eat(b, x.0)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> old(b).0@==preamble()+final(b).0@,
))]
fn check_header(b: &mut Cursor) -> Check<()> {
    eat(
        b,
        b"provable sort prop;\nsort bit;\nterm ok: bit;\nterm bad: bit;\nterm board ",
    )?;
    parameters(b, 2)?;
    eat(b, b": bit): prop;\n")?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(b).0@,preamble()+b.0@));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> primitives(names@),
))]
fn check_primitives(names: &[Cursor]) -> Check<()> {
    if names.len() < 3 {
        return Err(MATCH);
    }
    let mut ok = names[0];
    let mut bad = names[1];
    let mut board = names[2];
    eat(&mut ok, &OK)?;
    eat(&mut bad, &BAD)?;
    eat(&mut board, &BOARD)?;
    if !ok.0.is_empty() || !bad.0.is_empty() || !board.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(names@[0].0@,OK@));
        assert(ext_equal(names@[1].0@,BAD@));
        assert(ext_equal(names@[2].0@,BOARD@));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> s@!=reserved@ && (prefix && s.len()>=reserved.len()
        ==> s@.take(reserved@.len() as int)!=reserved@),
))]
fn distinct(s: &[u8], reserved: &[u8], prefix: bool) -> Check<()> {
    if s.len() < reserved.len() || (!prefix && s.len() != reserved.len()) {
        return Ok(());
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j<=reserved.len()<=s.len(),
        decreases reserved.len()-j,
    ))]
    while j < reserved.len() {
        if s[j] != reserved[j] {
            #[cfg(verus_keep_ghost)]
            proof! {assert(s@.take(reserved@.len() as int)[j as int]!=reserved@[j as int]);}
            return Ok(());
        }
        j += 1;
    }
    Err(MATCH)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r==letter(c),
))]
fn is_letter(c: u8) -> bool {
    (b'A' <= c && c <= b'Z') || (b'a' <= c && c <= b'z')
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> identifier(s@),
))]
fn check_identifier(s: &[u8]) -> Check<()> {
    if s.is_empty() || !is_letter(s[0]) {
        return Err(MATCH);
    }
    // A borrow wire such as b1w0 must remain distinct from a formal b1.
    let mut another_letter = false;
    let mut j = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1<=j<=s.len(),letter(s@[0]),
            forall |k:int| 1<=k<j ==> letter(#[trigger] s@[k]) || 48<=s@[k]<=57,
            another_letter ==> exists |k:int| 1<=k<j && letter(#[trigger] s@[k]),
        decreases s.len()-j,
    ))]
    while j < s.len() {
        let c = s[j];
        if is_letter(c) {
            another_letter = true;
            #[cfg(verus_keep_ghost)]
            proof! {assert(exists |k:int| 1<=k<j+1 && letter(#[trigger] s@[k]));}
        } else if c < b'0' || c > b'9' {
            return Err(MATCH);
        }
        j += 1;
    }
    if s[0] == b'b' && !another_letter {
        return Err(MATCH);
    }
    distinct(s, &OK, false)?;
    distinct(s, &BAD, false)?;
    distinct(s, &BOARD, false)?;
    distinct(s, b"prop", false)?;
    distinct(s, b"bit", false)?;
    distinct(s, b"f", false)?;
    distinct(s, b"t", false)?;
    distinct(s, b"row", true)?;
    distinct(s, b"link", true)?;
    distinct(s, b"calc", true)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> before(a@, b@),
))]
fn check_before(a: &[u8], b: &[u8]) -> Check<()> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=a.len(),i<=b.len(),
            forall |j:int| 0<=j<i ==> #[trigger] a@[j]==b@[j],
        decreases a.len()-i,
    ))]
    while i < a.len() && i < b.len() && a[i] == b[i] {
        i += 1;
    }
    if i == b.len() || (i < a.len() && a[i] >= b[i]) {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(first_difference(a@,b@,i as int));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> unique_names(names@),
))]
fn check_order(names: &[Cursor], order: &[usize]) -> Check<()> {
    if order.len() != names.len() {
        return Err(MATCH);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant order.len()==names.len()<=usize::MAX,ordered(names@,order@,i as int),
        decreases order.len()-i,
    ))]
    while i < order.len() {
        let id = order[i];
        if id >= names.len() {
            return Err(MATCH);
        }
        if i > 0 {
            check_before(names[order[i - 1]].0, names[id].0)?;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {complete_order(names@,order@);}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> hyp.0@==premise(64)+seq![32u8,41u8],
))]
fn check_premise(hyp: Cursor) -> Check<()> {
    let mut b = hyp;
    eat(&mut b, &[b'(', b' '])?;
    eat(&mut b, &BOARD)?;
    let mut k = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k<=64,hyp.0@==premise(k as int)+b.0@,
        decreases 64-k,
    ))]
    while k < 64 {
        eat(&mut b, &[b' '])?;
        eat(&mut b, &OK)?;
        #[cfg(verus_keep_ghost)]
        proof! {assert(ext_equal(hyp.0@,premise(k+1)+b.0@));}
        k += 1;
    }
    eat(&mut b, &[b' ', b')'])?;
    if !b.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(hyp.0@,premise(64)+seq![32u8,41u8]));}
    Ok(())
}

impl Expected<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires i<self.bodies@.len()+self.rows@.len(),self.bodies@.len()+3==self.names@.len()<=usize::MAX,
        ensures r.is_ok() ==> old(b).0@==start(*self,i as int)+final(b).0@,
    ))]
    fn check_start(&self, b: &mut Cursor, i: usize) -> Check<()> {
        let n = self.bodies.len();
        if i < n {
            eat(b, &[b'd', b'e', b'f', b' '])?;
            eat(b, self.names[i + 3].0)?;
            eat(b, &[b' '])?;
        } else {
            eat(b, &[b't', b'h', b'e', b'o', b'r', b'e', b'm', b' '])?;
        }
        #[cfg(verus_keep_ghost)]
        proof! {assert(ext_equal(old(b).0@,start(*self,i as int)+b.0@));}
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires i<self.bodies@.len()+self.rows@.len(),self.bodies@.len()+3==self.names@.len()<=usize::MAX,
        ensures r.is_ok() ==> separate(*self,i as int) && old(b).0@==content(*self,i as int)+final(b).0@,
    ))]
    fn check_content(&self, b: &mut Cursor, i: usize) -> Check<()> {
        let n = self.bodies.len();
        if i < n {
            expression(b, self.bodies[i])?;
        } else {
            expression(b, self.hyp)?;
            eat(b, &[b' ', b'$', b' ', b'>', b' ', b'$', b' '])?;
            expression(b, self.rows[i - n])?;
        }
        #[cfg(verus_keep_ghost)]
        proof! {assert(ext_equal(old(b).0@,content(*self,i as int)+b.0@));}
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires i<self.bodies@.len()+self.rows@.len(),self.bodies@.len()+3==self.names@.len()<=usize::MAX,
        ensures r.is_ok() ==> (lines(*self,i+1,final(b).0@) ==> lines(*self,i as int,old(b).0@)),
    ))]
    fn check_line(&self, b: &mut Cursor, i: usize) -> Check<()> {
        self.check_start(b, i)?;
        let _tag = self.label(b, i)?;
        eat(b, &[b'$', b' '])?;
        self.check_content(b, i)?;
        eat(b, &[b' ', b'$', b';', b'\n'])?;
        // Term 128 is the last fixed definition (three primitives precede it).
        if i == 125 && self.source.0.len().checked_sub(b.0.len()) != Some(SELECTORS.len()) {
            return Err(MATCH);
        }
        #[cfg(verus_keep_ghost)]
        proof! {add_line(*self,i as int,old(b).0@,_tag@,b.0@);}
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> source(*self) && unique_names(self.names@) && fixed(*self)
            && crate::board::generated(*self),
    ))]
    /// Supply term IDs in strict byte order of their names. The source stays in declaration order.
    pub fn check_source(&self, order: &[usize]) -> Check<()> {
        let n = self.bodies.len();
        if self.graph.is_empty()
            || self.graph.len() > self.rows.len()
            || self.aux.len() != self.rows.len() - self.graph.len()
        {
            return Err(MATCH);
        }
        if self.names.len() < 3 || n != self.names.len() - 3 || self.rows.len() > usize::MAX - n {
            return Err(MATCH);
        }
        let total = n + self.rows.len();
        crate::witness::check(*self)?;
        crate::board::check_generated(*self)?;
        if self.names.len() < 129 {
            return Err(MATCH);
        }
        let mut after = self.source;
        eat(&mut after, SELECTORS)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(self.source.0@.take(SELECTORS@.len() as int),SELECTORS@));
            assert(fixed(*self));
        }
        let mut b = self.source;
        check_primitives(self.names)?;
        check_order(self.names, order)?;
        let mut j = 3usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant 3<=j<=self.names@.len(),
                forall |k:int| 3<=k<j ==> identifier(#[trigger] self.names@[k].0@),
            decreases self.names@.len()-j,
        ))]
        while j < self.names.len() {
            check_identifier(self.names[j].0)?;
            j += 1;
        }
        check_premise(self.hyp)?;
        check_header(&mut b)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let len=preamble().len() as int;
            assert(ext_equal(self.source.0@.take(len),preamble()));
            assert(ext_equal(self.source.0@.skip(len),b.0@));
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i<=total,total==self.bodies@.len()+self.rows@.len(),
                self.names@.len()==self.bodies@.len()+3,self.names@.len()<=usize::MAX,
                lines(*self,i as int,b.0@) ==> source(*self),
            decreases total-i,
        ))]
        while i < total {
            self.check_line(&mut b, i)?;
            i += 1;
        }
        if !b.0.is_empty() {
            return Err(MATCH);
        }
        Ok(())
    }
}
