//! Objects (Backus 1978, section 11): an atom is a number or a text, truth is the atoms "T" and "F", a sequence is shared
//! and grows at its ends, and a store of cells keeps the order they came in.
use std::cell::RefCell;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

#[derive(Clone)]
pub enum Obj {
    Num(i64),
    Truth(bool),
    Text(Rc<str>),
    Seq(Seq),
    Cells(Store),
}
use Obj::*;

/// A text. The atoms of truth have a form of their own.
pub fn text(s: &str) -> Obj {
    match s {
        "T" => Truth(true),
        "F" => Truth(false),
        _ => Text(s.into()),
    }
}

/// n members of a shared vector from o on, or h before t.
#[derive(Clone)]
pub enum Seq {
    Part { b: Rc<RefCell<Vec<Obj>>>, o: usize, n: usize },
    Few(Rc<[Obj]>),
    Link(Rc<(Obj, Seq)>, usize),
}
impl Seq {
    pub fn len(&self) -> usize {
        match self {
            Seq::Part { n, .. } | Seq::Link(_, n) => *n,
            Seq::Few(a) => a.len(),
        }
    }
    pub fn get(&self, i: usize) -> Obj {
        let (mut s, mut i) = (self, i);
        loop {
            match s {
                Seq::Part { b, o, n } => {
                    assert!(i < *n, "a part that there is not");
                    return b.borrow()[o + i].clone();
                }
                Seq::Few(a) => return a[i].clone(),
                Seq::Link(l, _) if i == 0 => return l.0.clone(),
                Seq::Link(l, _) => {
                    s = &l.1;
                    i -= 1;
                }
            }
        }
    }
    pub fn each(&self, mut f: impl FnMut(&Obj)) {
        let mut s = self;
        loop {
            match s {
                Seq::Part { b, o, n } => return b.borrow()[*o..o + n].iter().for_each(f),
                Seq::Few(a) => return a.iter().for_each(f),
                Seq::Link(l, _) => {
                    f(&l.0);
                    s = &l.1;
                }
            }
        }
    }
    pub fn to_vec(&self) -> Vec<Obj> {
        let mut v = Vec::with_capacity(self.len());
        self.each(|x| v.push(x.clone()));
        v
    }
}
pub fn seq(v: Vec<Obj>) -> Obj {
    if v.len() <= 8 {
        Seq(Seq::Few(v.into()))
    } else {
        let n = v.len();
        Seq(Seq::Part { b: Rc::new(RefCell::new(v)), o: 0, n })
    }
}
pub fn phi() -> Obj {
    seq(vec![])
}

impl Obj {
    pub fn seq(&self) -> &Seq {
        match self {
            Seq(s) => s,
            _ => panic!("not a sequence: {}", self.show()),
        }
    }
    pub fn items(&self) -> Vec<Obj> {
        self.seq().to_vec()
    }
    pub fn num(&self) -> i64 {
        match self {
            Num(n) => *n,
            _ => panic!("not a number: {}", self.show()),
        }
    }
    pub fn str(&self) -> &str {
        match self {
            Text(s) => s,
            Truth(true) => "T",
            Truth(false) => "F",
            _ => panic!("not a text: {}", self.show()),
        }
    }
    pub fn is(&self) -> bool {
        matches!(self, Truth(true))
    }
    pub fn show(&self) -> String {
        match self {
            Num(n) => format!("N({n})"),
            Seq(s) => format!("S({})", s.to_vec().iter().map(Obj::show).collect::<Vec<_>>().join(",")),
            Cells(_) => "cells".into(),
            _ => format!("{:?}", self.str()),
        }
    }
}
impl PartialEq for Obj {
    fn eq(&self, y: &Obj) -> bool {
        match (self, y) {
            (Num(a), Num(b)) => a == b,
            (Truth(a), Truth(b)) => a == b,
            (Text(a), Text(b)) => a == b,
            (Seq(a), Seq(b)) => a.len() == b.len() && (a.to_vec() == b.to_vec()),
            _ => false,
        }
    }
}
impl Eq for Obj {}
impl Hash for Obj {
    fn hash<H: Hasher>(&self, h: &mut H) {
        match self {
            Num(n) => n.hash(h),
            Truth(b) => b.hash(h),
            Text(s) => s.hash(h),
            _ => panic!("the name of a cell is an atom"),
        }
    }
}

/* ---- sequences ---- */

pub fn at(none: Obj, x: &Obj, i: i64) -> Obj {
    let s = x.seq();
    if (i as usize) < s.len() { s.get(i as usize) } else { none }
}
pub fn tl(x: &Obj) -> Obj {
    match x.seq() {
        Seq::Link(l, _) => Seq(l.1.clone()),
        Seq::Few(a) => Seq(Seq::Few(a[1..].into())),
        Seq::Part { b, o, n } => Seq(Seq::Part { b: b.clone(), o: o + 1, n: n - 1 }),
    }
}
pub fn apndl(y: Obj, x: &Obj) -> Obj {
    let s = x.seq();
    if s.len() >= 8 {
        return Seq(Seq::Link(Rc::new((y, s.clone())), s.len() + 1));
    }
    let mut v = Vec::with_capacity(s.len() + 1);
    v.push(y);
    s.each(|x| v.push(x.clone()));
    seq(v)
}
/// Puts members after a sequence: in its vector, where that ends with it.
fn joined(x: &Seq, more: impl FnOnce(&mut Vec<Obj>)) -> Obj {
    if let Seq::Part { b, o, n } = x {
        let mut v = b.borrow_mut();
        if v.len() == o + n {
            more(&mut v);
            return Seq(Seq::Part { b: b.clone(), o: *o, n: v.len() - o });
        }
    }
    let mut v = x.to_vec();
    more(&mut v);
    seq(v)
}
pub fn apndr(x: &Obj, y: Obj) -> Obj {
    joined(x.seq(), |v| v.push(y))
}
pub fn cat(x: &Obj, y: &Obj) -> Obj {
    if x.seq().len() == 0 {
        return y.clone();
    }
    if y.seq().len() == 0 {
        return x.clone();
    }
    let more = y.items();
    joined(x.seq(), |v| v.extend(more))
}
pub fn extract(x: &Obj, i: i64, j: i64) -> Obj {
    let s = x.seq();
    let (i, j) = (i as usize, (j.min(s.len() as i64)) as usize);
    if i >= j {
        return phi();
    }
    if i == 0 && j == s.len() {
        return x.clone();
    }
    match s {
        Seq::Part { b, o, .. } => Seq(Seq::Part { b: b.clone(), o: o + i, n: j - i }),
        Seq::Few(a) => Seq(Seq::Few(a[i..j].into())),
        _ => seq(s.to_vec()[i..j].to_vec()),
    }
}
pub fn set(x: &Obj, i: i64, y: Obj) -> Obj {
    let mut v = x.items();
    if (i as usize) < v.len() {
        v[i as usize] = y;
    }
    seq(v)
}
pub fn reverse(x: &Obj) -> Obj {
    let mut v = x.items();
    v.reverse();
    seq(v)
}

/* ---- stores of cells: the newest has the map, and each before it says how it differs ---- */

/// The cells in the order they came in. One that is taken away leaves its place empty.
#[derive(Default, Clone)]
pub struct Map {
    places: HashMap<Obj, usize>,
    cells: Vec<(Obj, Option<Obj>)>,
}
impl Map {
    fn get(&self, k: &Obj) -> Option<Obj> {
        self.places.get(k).and_then(|i| self.cells[*i].1.clone())
    }
    fn put(&mut self, k: Obj, x: Option<Obj>) -> Option<Obj> {
        if let Some(&i) = self.places.get(&k) {
            if x.is_none() {
                self.places.remove(&k);
                if i + 1 == self.cells.len() {
                    return self.cells.pop().unwrap().1;
                }
            }
            return std::mem::replace(&mut self.cells[i].1, x);
        }
        if x.is_some() {
            self.places.insert(k.clone(), self.cells.len());
            self.cells.push((k, x));
        }
        None
    }
}
pub enum State {
    Now(Map),
    Before(Obj, Option<Obj>, Store),
}
#[derive(Clone)]
pub struct Store(Rc<RefCell<State>>);
impl Store {
    pub fn new(m: Map) -> Store {
        Store(Rc::new(RefCell::new(State::Now(m))))
    }
    fn root(&self) {
        let mut chain = vec![];
        let mut s = self.clone();
        loop {
            let next = match &*s.0.borrow() {
                State::Now(_) => break,
                State::Before(_, _, n) => n.clone(),
            };
            chain.push(std::mem::replace(&mut s, next));
        }
        while let Some(p) = chain.pop() {
            let State::Before(k, x, _) = p.0.replace(State::Now(Map::default())) else { unreachable!() };
            let State::Now(mut m) = s.0.replace(State::Now(Map::default())) else { unreachable!() };
            let now = m.put(k.clone(), x);
            s.0.replace(State::Before(k, now, p.clone()));
            p.0.replace(State::Now(m));
            s = p;
        }
    }
    pub fn with<R>(&self, f: impl FnOnce(&Map) -> R) -> R {
        if !matches!(&*self.0.borrow(), State::Now(_)) {
            self.root();
        }
        match &*self.0.borrow() {
            State::Now(m) => f(m),
            _ => unreachable!(),
        }
    }
}
fn cells(s: &Obj) -> &Store {
    match s {
        Cells(c) => c,
        _ => panic!("not a store: {}", s.show()),
    }
}
pub fn none() -> Obj {
    Cells(Store::new(Map::default()))
}
pub fn fetch(none: Obj, s: &Obj, k: &Obj) -> Obj {
    cells(s).with(|m| m.get(k)).unwrap_or(none)
}
pub fn has(s: &Obj, k: &Obj) -> bool {
    cells(s).with(|m| m.places.contains_key(k))
}
pub fn store(s: &Obj, k: Obj, x: Obj) -> Obj {
    let c = cells(s);
    if c.with(|m| m.places.is_empty()) {
        let mut m = Map::default();
        m.put(k, Some(x));
        return Cells(Store::new(m)); // the empty store stands at many beginnings
    }
    let State::Now(mut m) = c.0.replace(State::Now(Map::default())) else { unreachable!() };
    let was = m.put(k.clone(), Some(x));
    let r = Store::new(m);
    c.0.replace(State::Before(k, was, r.clone()));
    Cells(r)
}
pub fn remove(s: &Obj, k: &Obj) -> Obj {
    let mut m = cells(s).with(Map::clone);
    m.put(k.clone(), None);
    Cells(Store::new(m))
}
pub fn values(s: &Obj) -> Obj {
    seq(cells(s).with(|m| m.cells.iter().filter_map(|c| c.1.clone()).collect()))
}

/* ---- texts: their characters are those of Unicode ---- */

pub fn size(x: &Obj) -> i64 {
    let s = x.str();
    (if s.is_ascii() { s.len() } else { s.chars().count() }) as i64
}
pub fn codes(x: &Obj) -> Obj {
    seq(x.str().chars().map(|c| Num(c as i64)).collect())
}
pub fn ofcodes(x: &Obj) -> Obj {
    let mut s = String::new();
    x.seq().each(|c| s.push(char::from_u32(c.num() as u32).unwrap_or('\u{fffd}')));
    text(&s)
}
pub fn sub(x: &Obj, i: i64, j: i64) -> Obj {
    let s = x.str();
    if s.is_ascii() {
        let j = (j.max(0) as usize).min(s.len());
        return text(if (i as usize) < j { &s[i as usize..j] } else { "" });
    }
    text(&s.chars().skip(i as usize).take((j - i).max(0) as usize).collect::<String>())
}
pub fn split(x: &Obj, sep: &Obj) -> Obj {
    seq(x.str().split(sep.str()).map(text).collect())
}
fn write(s: &mut String, x: &Obj) {
    match x {
        Num(n) => s.push_str(&n.to_string()),
        _ => s.push_str(x.str()),
    }
}
pub fn implode(sep: &str, x: &Obj) -> Obj {
    let mut s = String::new();
    let mut first = true;
    x.seq().each(|y| {
        if !first {
            s.push_str(sep);
        }
        first = false;
        write(&mut s, y);
    });
    text(&s)
}
pub fn together(xs: &[Obj]) -> Obj {
    let mut s = String::new();
    xs.iter().for_each(|x| write(&mut s, x));
    text(&s)
}
pub fn bytes(x: &Obj) -> Obj {
    seq(x.str().bytes().map(|b| Num(b as i64)).collect())
}
pub fn ofbytes(x: &Obj) -> Obj {
    text(&String::from_utf8(x.items().iter().map(|b| b.num() as u8).collect()).unwrap_or_default())
}
/// The order of numbers, and of texts by their characters, which is that of their bytes.
pub fn less(x: &Obj, y: &Obj) -> bool {
    match (x, y) {
        (Num(a), Num(b)) => a < b,
        _ => x.str() < y.str(),
    }
}
