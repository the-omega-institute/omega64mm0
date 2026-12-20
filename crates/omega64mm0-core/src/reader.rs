//! MM0B v1 byte reads shared by declaration, proof and unification streams.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type Check<T> = Result<T, &'static str>;
pub const CODE: &str = "invalid MMB command";
pub const BOUNDS: &str = "invalid MMB offset";

#[derive(Clone, Copy)]
pub struct Cursor<'a>(pub &'a [u8]);

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) proof fn encoding_errors()
    ensures CODE!="MMB stale reference", BOUNDS!="MMB stale reference",
{}

pub open spec fn little(b: Seq<u8>, n: int) -> int {
    (if n>0 { b[0] as int } else { 0 })
    + (if n>1 { 256 * b[1] } else { 0 })
    + (if n>2 { 65536 * b[2] } else { 0 })
    + (if n>3 { 16777216 * b[3] } else { 0 })
}

pub open spec fn width(tag: u8) -> int {
    if tag < 64 {0} else if tag < 128 {1} else if tag < 192 {2} else {4}
}

pub open spec fn operand(b: Seq<u8>) -> int {
    little(b.skip(1),width(b[0]))
}

pub open spec fn canonical(b: Seq<u8>) -> bool {
    &&& b.len() > 0
    &&& 1 + width(b[0]) <= b.len()
    &&& width(b[0]) == (if operand(b)==0 {0int} else if operand(b)<256 {1}
        else if operand(b)<65536 {2} else {4})
}

pub open spec fn declaration(b: Seq<u8>, op: usize) -> bool {
    &&& canonical(b)
    &&& b[0] % 64 == op
    &&& 1 + width(b[0]) <= operand(b) <= b.len()
}

// A command may be followed by different declarations in another file.
pub(crate) proof fn command_prefix(b:Seq<u8>,c:Seq<u8>,used:int)
    requires canonical(b),1+width(b[0])<=used<=b.len(),used<=c.len(),
        b.take(used)==c.take(used),
    ensures canonical(c),b[0]==c[0],operand(b)==operand(c),
        b.skip(1+width(b[0])).take(used-1-width(b[0]))
            ==c.skip(1+width(c[0])).take(used-1-width(c[0])),
{
    assert(b[0]==b.take(used)[0] && c[0]==c.take(used)[0]);
    let n=width(b[0]);
    assert forall |i:int| 0<=i<n implies b.skip(1)[i]==c.skip(1)[i] by {
        assert(b.take(used)[i+1]==b[i+1]);
        assert(c.take(used)[i+1]==c[i+1]);
    }
    assert(ext_equal(b.skip(1+n).take(used-1-n),b.take(used).skip(1+n)));
    assert(ext_equal(c.skip(1+n).take(used-1-n),c.take(used).skip(1+n)));
}

proof fn split_body(b: Seq<u8>, h: int, end: int)
    requires 0 <= h <= end <= b.len(),
    ensures
        b.skip(h).take(end-h) == b.subrange(h,end),
        b.skip(h).skip(end-h) == b.skip(end),
{
    assert(ext_equal(b.skip(h).take(end-h), b.subrange(h,end)));
    assert(ext_equal(b.skip(h).skip(end-h), b.skip(end)));
}
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() == (n <= old(self).0@.len()),
            r.is_err() ==> r.unwrap_err()==BOUNDS,
            r.is_err() ==> final(self).0@ == old(self).0@,
            r.is_ok() ==> r.unwrap()@ == old(self).0@.take(n as int)
                && final(self).0@ == old(self).0@.skip(n as int),
    ))]
    pub fn take(&mut self, n: usize) -> Check<&'a [u8]> {
        if self.0.len() < n {
            return Err(BOUNDS);
        }
        let (data, rest) = self.0.split_at(n);
        self.0 = rest;
        Ok(data)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() == (n <= 4 && n <= old(self).0@.len()),
            r.is_err() ==> r.unwrap_err()==BOUNDS,
            r.is_err() ==> final(self).0@ == old(self).0@,
            r.is_ok() ==> r.unwrap() == little(old(self).0@,n as int)
                && final(self).0@ == old(self).0@.skip(n as int),
    ))]
    pub fn number(&mut self, n: usize) -> Check<usize> {
        if n > 4 {
            return Err(BOUNDS);
        }
        let b = self.take(n)?;
        let mut v = 0usize;
        if n > 0 {
            v = b[0] as usize;
        }
        if n > 1 {
            v += 256 * b[1] as usize;
        }
        if n > 2 {
            v += 65536 * b[2] as usize;
        }
        if n > 3 {
            v += 16777216 * b[3] as usize;
        }
        Ok(v)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() == canonical(old(self).0@),
            r.is_err() ==> final(self).0@ == old(self).0@,
            r.is_err() ==> r.unwrap_err()==if old(self).0@.len()==0
                || old(self).0@.len()<1+width(old(self).0@[0]) {BOUNDS} else {CODE},
            r.is_ok() ==> r.unwrap().0 == old(self).0@[0] % 64
                && r.unwrap().1 == operand(old(self).0@)
                && final(self).0@ == old(self).0@.skip(1+width(old(self).0@[0]))
                && final(self).0@.len() < old(self).0@.len(),
    ))]
    #[inline(always)]
    pub fn command(&mut self) -> Check<(usize, usize)> {
        let mut next = *self;
        let tag = next.number(1)?;
        let arg = if tag < 64 {
            0
        } else {
            let (n, min) = if tag < 128 {
                (1, 1)
            } else if tag < 192 {
                (2, 256)
            } else {
                (4, 65536)
            };
            let arg = next.number(n)?;
            if arg < min {
                return Err(CODE);
            }
            #[cfg(verus_keep_ghost)]
            proof! { split_body(self.0@, 1, 1+n); }
            arg
        };
        self.0 = next.0;
        Ok((tag % 64, arg))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() == declaration(old(self).0@,expected),
            r.is_err() ==> final(self).0@ == old(self).0@,
            r.is_ok() ==> r.unwrap().0@ ==
                old(self).0@.subrange(1+width(old(self).0@[0]),operand(old(self).0@))
                && final(self).0@ == old(self).0@.skip(operand(old(self).0@))
                && final(self).0@.len() < old(self).0@.len(),
    ))]
    pub fn statement(&mut self, expected: usize) -> Check<Cursor<'a>> {
        let mut next = *self;
        let (op, size) = next.command()?;
        if op != expected {
            return Err("unexpected MMB declaration");
        }
        let header = self.0.len() - next.0.len();
        if size < header {
            return Err(BOUNDS);
        }
        let body = next.take(size - header)?;
        #[cfg(verus_keep_ghost)]
        proof! { split_body(self.0@,header as int,size as int); }
        self.0 = next.0;
        Ok(Cursor(body))
    }
}
