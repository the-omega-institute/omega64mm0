//! Read the independently supplied program and goal bytes.
extern crate alloc;
use crate::{Goal, Node, OPS};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[derive(Debug)]
pub enum Error {
    Syntax(usize),
    Limit,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn white(c:u8)->bool {c==9 || c==12 || c==13 || c==32}
spec fn blank(s:Seq<u8>,a:int,b:int)->bool {
    &&& 0<=a<=b<=s.len()
    &&& forall |j:int| a<=j<b ==> white(#[trigger] s[j])
}

spec fn field(s:Seq<u8>,p:int,end:int,a:int,b:int)->bool {
    &&& blank(s,p,a) && a<=b<=end<=s.len()
    &&& forall |j:int| a<=j<b ==> !white(#[trigger] s[j])
    &&& b==end || (b>a && white(s[b]))
}

spec fn mnemonic(s:Seq<u8>,a:int,b:int,op:u64)->bool {
    &&& 1<=op<=33
    &&& a<b && s.subrange(a,b)==OPS@[op-1].spec_bytes()
}

spec fn digit(c:u8)->int {
    if 48<=c<=57 {c-48} else if 65<=c<=70 {c-55} else if 97<=c<=102 {c-87} else {-1}
}

spec fn value(s:Seq<u8>,a:int,b:int,base:int)->int
    decreases b-a,
{
    if b<=a {0} else {value(s,a,b-1,base)*base+digit(s[b-1])}
}

spec fn digits(s:Seq<u8>,a:int,b:int,base:int,v:u64)->bool {
    &&& 0<=a<b<=s.len()
    &&& forall |j:int| a<=j<b ==> 0<=digit(#[trigger] s[j])<base
    &&& value(s,a,b,base)==v
}

spec fn number(s:Seq<u8>,a:int,b:int,goal:bool,edge:bool,v:u64)->bool {
    &&& 0<=a<b<=s.len()
    &&& if edge {!goal && s[a]==36 && digits(s,a+1,b,10,v)}
        else if goal && s[a]==43 {digits(s,a+1,b,10,v)}
        else if !goal && a+1<b && s[a]==48 && s[a+1]==120 {digits(s,a+2,b,16,v)}
        else {digits(s,a,b,10,v)}
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r==white(c),
))]
fn space(c: u8) -> bool {
    matches!(c, b'\t' | 12 | b'\r' | b' ')
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires p<=end<=s.len(),
    ensures field(s@,p as int,end as int,r.0 as int,r.1 as int),
))]
fn token(s: &[u8], p: usize, end: usize) -> (usize, usize) {
    let mut a = p;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant p<=a<=end<=s.len(),blank(s@,p as int,a as int),
        decreases end-a,
    ))]
    while a < end && space(s[a]) {
        a += 1;
    }
    let mut b = a;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant a<=b<=end<=s.len(), a<end ==> !white(s@[a as int]),
            forall |j:int| a<=j<b ==> !white(#[trigger] s@[j]),
        decreases end-b,
    ))]
    while b < end && !space(s[b]) {
        b += 1;
    }
    (a, b)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires a<=b<=s.len(),
    ensures r.is_some() ==> mnemonic(s@,a as int,b as int,r.unwrap()),
))]
fn opcode(s: &[u8], a: usize, b: usize) -> Option<u64> {
    if a == b {
        return None;
    }
    let mut k = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k<=33,a<b<=s.len(),
        decreases 33-k,
    ))]
    while k < 33 {
        let name = OPS[k].as_bytes();
        if b - a == name.len() {
            let mut j = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant j<=name.len()==b-a,a<b<=s.len(),
                    forall |l:int| 0<=l<j ==> #[trigger] name@[l]==s@[a+l],
                decreases name.len()-j,
            ))]
            while j < name.len() && s[a + j] == name[j] {
                j += 1;
            }
            if j == name.len() {
                #[cfg(verus_keep_ghost)]
                proof! {assert(ext_equal(s@.subrange(a as int,b as int),name@));}
                return Some(k as u64 + 1);
            }
        }
        k += 1;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires a<=b<=s.len(), base==10 || base==16,
    ensures r.is_some() ==> digits(s@,a as int,b as int,base as int,r.unwrap()),
))]
fn decimal_or_hex(s: &[u8], a: usize, b: usize, base: u64) -> Option<u64> {
    if a == b {
        return None;
    }
    let mut v = 0u64;
    let mut j = a;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant a<=j<=b<=s.len(), base==10 || base==16,
            forall |k:int| a<=k<j ==> 0<=digit(#[trigger] s@[k])<base,
            v==value(s@,a as int,j as int,base as int),
        decreases b-j,
    ))]
    while j < b {
        let c = s[j];
        let d = match c {
            b'0'..=b'9' => c - b'0',
            b'A'..=b'F' => c - b'A' + 10,
            b'a'..=b'f' => c - b'a' + 10,
            _ => return None,
        } as u64;
        if d >= base {
            return None;
        }
        v = v.checked_mul(base)?.checked_add(d)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(digit(c)==d);
            assert(value(s@,a as int,j+1,base as int)==v);
        }
        j += 1;
    }
    Some(v)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires a<=b<=s.len(),
    ensures r.is_some() ==> number(s@,a as int,b as int,goal,r.unwrap().0,r.unwrap().1),
))]
fn numeral(s: &[u8], a: usize, b: usize, goal: bool) -> Option<(bool, u64)> {
    if a == b {
        return None;
    }
    let edge = !goal && s[a] == b'$';
    let v = if edge || (goal && s[a] == b'+') {
        decimal_or_hex(s, a + 1, b, 10)?
    } else if !goal && b - a >= 2 && s[a] == b'0' && s[a + 1] == b'x' {
        decimal_or_hex(s, a + 2, b, 16)?
    } else {
        decimal_or_hex(s, a, b, 10)?
    };
    Some((edge, v))
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn line(s:Seq<u8>,p:int,goal:bool,end:int,next:int)->bool {
    &&& 0<=p<=end<=next<=s.len() && p<next
    &&& forall |j:int| p<=j<end ==> (#[trigger] s[j])!=10 && (goal || s[j]!=35)
    &&& end==s.len() || s[end]==10 || (!goal && s[end]==35)
    &&& (next==s.len() || s[next-1]==10)
    &&& forall |j:int| p<=j<next-1 ==> (#[trigger] s[j])!=10
    &&& end< s.len() ==> end<next
}

spec fn operand(s:Seq<u8>,p:int,end:int,b:int,goal:bool,edge:bool,v:u64)->bool {
    exists |a:int| #[trigger] field(s,p,end,a,b) && number(s,a,b,goal,edge,v)
}

spec fn edge(mask:u64,bit:u64)->bool {mask&bit!=0}

spec fn triple_at(s:Seq<u8>,p:int,end:int,q:int,goal:bool,n:Node,x:int,y:int)->bool {
    &&& n.refs<8
    &&& (goal ==> n.refs==0)
    &&& operand(s,p,end,x,goal,edge(n.refs,1),n.x)
    &&& operand(s,x,end,y,goal,edge(n.refs,2),n.y)
    &&& operand(s,y,end,q,goal,edge(n.refs,4),n.z)
}
spec fn triple(s:Seq<u8>,p:int,end:int,q:int,goal:bool,n:Node)->bool {
    exists |x:int,y:int| #[trigger] triple_at(s,p,end,q,goal,n,x,y)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires p<s.len(),
    ensures p<r.1<=s.len(),p<=r.0<=r.1,
        line(s@,p as int,goal,r.0 as int,r.1 as int),
))]
fn bounds(s: &[u8], p: usize, goal: bool) -> (usize, usize) {
    let mut end = p;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant p<=end<=s.len(),
            forall |j:int| p<=j<end ==> (#[trigger] s@[j])!=10 && (goal || s@[j]!=35),
        decreases s.len()-end,
    ))]
    while end < s.len() && s[end] != b'\n' && (goal || s[end] != b'#') {
        end += 1;
    }
    let mut next = end;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant p<=end<=next<=s.len(),
            forall |j:int| p<=j<next ==> (#[trigger] s@[j])!=10,
        decreases s.len()-next,
    ))]
    while next < s.len() && s[next] != b'\n' {
        next += 1;
    }
    if next < s.len() {
        next += 1;
    }
    (end, next)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires p<=end<=s.len(),
    ensures r.is_some() ==> ({
        let (b,e,v)=r.unwrap();
        &&& p<b<=end && (goal ==> !e)
        &&& operand(s@,p as int,end as int,b as int,goal,e,v)
    }),
))]
fn slot(s: &[u8], p: usize, end: usize, goal: bool) -> Option<(usize, bool, u64)> {
    let (a, b) = token(s, p, end);
    let (edge, v) = numeral(s, a, b, goal)?;
    Some((b, edge, v))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires p<=end<=s.len(),
    ensures r.is_some() ==> ({
        let (q,n)=r.unwrap();
        &&& p<q<=end && n.op==op
        &&& triple(s@,p as int,end as int,q as int,goal,n)
    }),
))]
fn operands(s: &[u8], p: usize, end: usize, goal: bool, op: u64) -> Option<(usize, Node)> {
    let (i, a, x) = slot(s, p, end, goal)?;
    let (j, b, y) = slot(s, i, end, goal)?;
    let (q, c, z) = slot(s, j, end, goal)?;
    let refs = (a as u64) | ((b as u64) << 1) | ((c as u64) << 2);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(refs<8 && (refs&1!=0)==a && (refs&2!=0)==b && (refs&4!=0)==c
            && (!a && !b && !c ==> refs==0)) by(bit_vector)
            requires refs==(a as u64) | ((b as u64)<<1) | ((c as u64)<<2);
        assert(triple_at(s@,p as int,end as int,q as int,goal,Node{op,refs,x,y,z},i as int,j as int));
        assert(triple(s@,p as int,end as int,q as int,goal,Node{op,refs,x,y,z}));
    }
    Some((q, Node { op, refs, x, y, z }))
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn row_at(s:Seq<u8>,p:int,end:int,goal:bool,n:Node,v:u64,a:int,b:int,q:int,r:int)->bool {
    &&& field(s,p,end,a,b)
    &&& mnemonic(s,a,b,n.op)
    &&& triple(s,b,end,q,goal,n)
    &&& if goal {operand(s,q,end,r,true,false,v)} else {r==q && v==0}
    &&& blank(s,r,end)
}

spec fn row(s:Seq<u8>,p:int,end:int,goal:bool,n:Node,v:u64)->bool {
    exists |a:int,b:int,q:int,r:int| #[trigger] row_at(s,p,end,goal,n,v,a,b,q,r)
}

spec fn observation(g:Goal)->Node {
    Node{op:g.op,refs:0,x:g.x,y:g.y,z:g.z}
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires _start<=end<=s.len(),field(s@,_start as int,end as int,a as int,b as int),
    ensures r.is_some() ==> row(s@,_start as int,end as int,goal,r.unwrap().0,r.unwrap().1) &&
        (goal ==> r.unwrap().0.refs==0),
))]
fn read_row(
    s: &[u8],
    _start: usize,
    end: usize,
    a: usize,
    b: usize,
    goal: bool,
) -> Option<(Node, u64)> {
    let op = opcode(s, a, b)?;
    let (q, n) = operands(s, b, end, goal, op)?;
    let (r, _, v) = if goal {
        slot(s, q, end, true)?
    } else {
        (q, false, 0)
    };
    if token(s, r, end).0 != end {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(row_at(s@,_start as int,end as int,goal,n,v,a as int,b as int,q as int,r as int));
        assert(row(s@,_start as int,end as int,goal,n,v));
    }
    Some((n, v))
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn source_line(s:Seq<u8>,p:int,next:int,end:int,n:Option<Node>)->bool {
    &&& line(s,p,false,end,next)
    &&& match n {
        None=>blank(s,p,end),
        Some(x)=>row(s,p,end,false,x,0),
    }
}

spec fn target_line(s:Seq<u8>,p:int,next:int,end:int,g:Goal)->bool {
    line(s,p,true,end,next) && row(s,p,end,true,observation(g),g.out)
}

spec fn program_prefix(s:Seq<u8>,next:int,g:Seq<Node>)->bool
    decreases next,
{
    if next<=0 {next==0 && g.len()==0}
    else {
        (exists |p:int,end:int| 0<=p<next && #[trigger] source_line(s,p,next,end,None)
            && program_prefix(s,p,g)) ||
        (g.len()>0 && exists |p:int,end:int| 0<=p<next && #[trigger] source_line(s,p,next,end,Some(g.last()))
            && program_prefix(s,p,g.drop_last()))
    }
}

spec fn goal_prefix(s:Seq<u8>,next:int,g:Seq<Goal>)->bool
    decreases next,
{
    if next<=0 {next==0 && g.len()==0}
    else {
        g.len()>0 && exists |p:int,end:int| 0<=p<next && #[trigger] target_line(s,p,next,end,g.last())
            && goal_prefix(s,p,g.drop_last())
    }
}

pub closed spec fn source(s:Seq<u8>,g:Seq<Node>)->bool {
    s.len()<=524288 && g.len()<=4096 && program_prefix(s,s.len() as int,g)
}

pub closed spec fn target(s:Seq<u8>,g:Seq<Goal>)->bool {
    s.len()<=524288 && g.len()<=4096 && goal_prefix(s,s.len() as int,g)
}
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn skip(s:Seq<u8>,p:usize,next:usize,end:usize,g:Seq<Node>)
    requires program_prefix(s,p as int,g),source_line(s,p as int,next as int,end as int,None),
    ensures program_prefix(s,next as int,g),
{
    assert(exists |a:int,b:int| 0<=a<next && #[trigger] source_line(s,a,next as int,b,None)
        && program_prefix(s,a,g));
    reveal_with_fuel(program_prefix,2);
}

proof fn extend_program(s:Seq<u8>,p:usize,next:usize,end:usize,g:Seq<Node>,n:Node)
    requires program_prefix(s,p as int,g),source_line(s,p as int,next as int,end as int,Some(n)),
    ensures program_prefix(s,next as int,g.push(n)),
{
    assert(g.push(n).last()==n);
    assert(ext_equal(g.push(n).drop_last(),g));
    assert(exists |a:int,b:int| 0<=a<next && #[trigger] source_line(s,a,next as int,b,Some(n))
        && program_prefix(s,a,g));
    reveal_with_fuel(program_prefix,2);
}

proof fn extend_goals(s:Seq<u8>,p:usize,next:usize,end:usize,g:Seq<Goal>,n:Goal)
    requires goal_prefix(s,p as int,g),target_line(s,p as int,next as int,end as int,n),
    ensures goal_prefix(s,next as int,g.push(n)),
{
    assert(g.push(n).last()==n);
    assert(ext_equal(g.push(n).drop_last(),g));
    assert(exists |a:int,b:int| 0<=a<next && #[trigger] target_line(s,a,next as int,b,n)
        && goal_prefix(s,a,g));
    reveal_with_fuel(goal_prefix,2);
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> source(s@,r.unwrap()@),
))]
pub fn program(s: &[u8]) -> Result<Vec<Node>, Error> {
    if s.len() > 524288 {
        return Err(Error::Limit);
    }
    let mut graph = Vec::new();
    let mut p = 0usize;
    let mut line_no = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant line_no<=p<=s.len()<=524288, graph.len()<=4096,
            program_prefix(s@,p as int,graph@),
        decreases s.len()-p,
    ))]
    while p < s.len() {
        line_no += 1;
        let (end, next) = bounds(s, p, false);
        let (a, b) = token(s, p, end);
        if a == end {
            #[cfg(verus_keep_ghost)]
            proof! {skip(s@,p,next,end,graph@);}
        } else {
            if graph.len() == 4096 {
                return Err(Error::Limit);
            }
            let Some((n, _)) = read_row(s, p, end, a, b, false) else {
                return Err(Error::Syntax(line_no));
            };
            #[cfg(verus_keep_ghost)]
            proof! {extend_program(s@,p,next,end,graph@,n);}
            graph.push(n);
        }
        p = next;
    }
    Ok(graph)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> target(s@,r.unwrap()@),
))]
pub fn goals(s: &[u8]) -> Result<Vec<Goal>, Error> {
    if s.len() > 524288 {
        return Err(Error::Limit);
    }
    let mut goals = Vec::new();
    let mut p = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant p<=s.len()<=524288,goals.len()<=4096,goal_prefix(s@,p as int,goals@),
        decreases s.len()-p,
    ))]
    while p < s.len() {
        let (end, next) = bounds(s, p, true);
        let (a, b) = token(s, p, end);
        let Some((n, out)) = read_row(s, p, end, a, b, true) else {
            return Err(Error::Syntax(goals.len() + 1));
        };
        if goals.len() == 4096 {
            return Err(Error::Limit);
        }
        let g = Goal {
            op: n.op,
            x: n.x,
            y: n.y,
            z: n.z,
            out,
        };
        #[cfg(verus_keep_ghost)]
        proof! {extend_goals(s@,p,next,end,goals@,g);}
        goals.push(g);
        p = next;
    }
    Ok(goals)
}
