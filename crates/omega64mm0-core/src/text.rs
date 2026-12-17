//! Canonical byte spelling of one selector expression, using the same
//! application handles as the stripped proof. No expansion into a string.
use crate::conversion::{App, VAR};
use crate::machine::State;
use crate::reader::Cursor;
use crate::unify::{prepend, LIMIT, MATCH};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type Check<T> = Result<T, &'static str>;

#[derive(Clone, Copy)]
pub struct Expected<'a> {
    pub source: Cursor<'a>,
    pub preamble: Cursor<'a>,
    pub names: &'a [Cursor<'a>],
    pub bodies: &'a [Cursor<'a>],
    pub rows: &'a [Cursor<'a>],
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
fn eat(b: &mut Cursor, expected: &[u8]) -> Check<()> {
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
pub open spec fn corresponds(t:Expected,i:usize,thm:bool,st:State,e:usize,vars:usize)->bool{
    let a=st.arena@;
    let nt=t.names@.len() as int;
    if thm {
        &&& nt<=i<nt+t.rows@.len() && vars==0 && st.hyp.is_some()
        &&& spells(a,t.names@,0,t.hyp.0@,seq![st.hyp.unwrap()])
        &&& spells(a,t.names@,0,t.rows@[i-nt].0@,seq![e])
    }else{
        &&& 3<=i<nt && i-3<t.bodies@.len() && st.hyp.is_none()
        &&& spells(a,t.names@,vars,t.bodies@[i-3].0@,seq![e])
    }
}
}

impl Expected<'_> {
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
            matches(&st.arena, e, self.rows[i - nt], self.names, 0, work)
        } else {
            if i < 3 || i >= nt || i - 3 >= self.bodies.len() || st.hyp.is_some() {
                return Err(MATCH);
            }
            matches(&st.arena, e, self.bodies[i - 3], self.names, vars, work)
        }
    }
}

// The external producer fixes signature and theorem label spelling. No
// signature may cross a line, a declaration end or an expression delimiter.
#[cfg(verus_keep_ghost)]
verus! {
spec fn field(x:Seq<u8>)->bool {
    x.len()>0 && forall |k:int| 0<=k<x.len() ==> 32<=x[k]<=126 && x[k]!=36 && x[k]!=59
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
spec fn line(t:Expected,i:int,b:Seq<u8>,label:Seq<u8>,rest:Seq<u8>)->bool {
    field(label) && b==start(t,i)+(label+(seq![36u8,32u8]+(content(t,i)+(seq![32u8,36u8,59u8,10u8]+rest))))
}
spec fn lines(t:Expected,i:int,b:Seq<u8>)->bool
    decreases t.bodies@.len()+t.rows@.len()-i,
{
    if i>=t.bodies@.len()+t.rows@.len() {b.len()==0}
    else {exists |label:Seq<u8>,rest:Seq<u8>| #[trigger] line(t,i,b,label,rest) && lines(t,i+1,rest)}
}
pub closed spec fn source(t:Expected)->bool {
    let src=t.source.0@;
    let n=t.preamble.0@.len() as int;
    &&& n<=src.len() && src.take(n)==t.preamble.0@
    &&& lines(t,0,src.skip(n))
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
    ensures r.is_ok() ==> field(r.unwrap()@) && old(b).0@==r.unwrap()@+final(b).0@,
))]
fn label<'a>(b: &mut Cursor<'a>) -> Check<&'a [u8]> {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j<=b.0.len(),forall |k:int| 0<=k<j ==> 32<=b.0@[k]<=126 && b.0@[k]!=36 && b.0@[k]!=59,
        decreases b.0.len()-j,
    ))]
    while j < b.0.len() && b.0[j] != b'$' {
        let ch = b.0[j];
        if ch < 32 || ch > 126 || ch == b';' {
            return Err(MATCH);
        }
        j += 1;
    }
    if j == 0 {
        return Err(MATCH);
    }
    let s = b.take(j)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(old(b).0@,s@+b.0@));
        assert forall |k:int| 0<=k<s@.len() implies 32<=s@[k]<=126 && s@[k]!=36 && s@[k]!=59 by {
            assert(s@[k]==old(b).0@[k]);
        }
    }
    Ok(s)
}

// Parentheses surrounding a whole application are internal to the target
// table. The outer pair disappears between the two MM0 dollar delimiters.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> old(b).0@==interior(x.0@)+final(b).0@,
))]
fn expression(b: &mut Cursor, x: Cursor) -> Check<()> {
    let n = x.0.len();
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
        ensures r.is_ok() ==> old(b).0@==content(*self,i as int)+final(b).0@,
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
        let _tag = label(b)?;
        eat(b, &[b'$', b' '])?;
        self.check_content(b, i)?;
        eat(b, &[b' ', b'$', b';', b'\n'])?;
        #[cfg(verus_keep_ghost)]
        proof! {add_line(*self,i as int,old(b).0@,_tag@,b.0@);}
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> source(*self),
    ))]
    pub fn check_source(&self) -> Check<()> {
        let n = self.bodies.len();
        if self.names.len() < 3 || n != self.names.len() - 3 || self.rows.len() > usize::MAX - n {
            return Err(MATCH);
        }
        let total = n + self.rows.len();
        let mut b = self.source;
        eat(&mut b, self.preamble.0)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let len=self.preamble.0@.len() as int;
            assert(ext_equal(self.source.0@.take(len),self.preamble.0@));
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
