//! AREST's evaluator in Rust (Backus 1978, sections 11, 13 and 14). Rust has no functions of any number of arguments, so it
//! reads the calls of the shared file as a text. A definition is made steps over the places of its arguments the first time
//! it is applied: its forms are applied to those places, `COMP` puts one after the other, `CONS` keeps the parts apart, a
//! selector takes its part, and only what a primitive has to do is left to be done.
use crate::object::{self as o, *};
use std::cell::{OnceCell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;
use Obj::*;

/* ---- the shared file ---- */

struct Reader<'a>(&'a [u8], usize);
impl Reader<'_> {
    fn space(&mut self) -> bool {
        while self.1 < self.0.len() && (self.0[self.1] <= b' ' || matches!(self.0[self.1], b',' | b';')) {
            self.1 += 1;
        }
        self.1 < self.0.len()
    }
    fn word(&mut self) -> String {
        self.space();
        let a = self.1;
        while self.0[self.1] != b'(' {
            self.1 += 1;
        }
        self.1 += 1;
        String::from_utf8_lossy(&self.0[a..self.1 - 1]).into()
    }
    fn close(&mut self) {
        self.space();
        assert!(self.0[self.1] == b')', "a call without its end at {}", self.1);
        self.1 += 1;
    }
    fn string(&mut self) -> String {
        self.space();
        self.1 += 1;
        let mut b = vec![];
        loop {
            let c = self.0[self.1];
            self.1 += 1;
            match c {
                b'"' => return String::from_utf8(b).expect("a text"),
                b'\\' => {
                    let e = self.0[self.1];
                    self.1 += 1;
                    match e {
                        b'n' => b.push(b'\n'),
                        b'r' => b.push(b'\r'),
                        b't' => b.push(b'\t'),
                        b'u' => {
                            let n = u32::from_str_radix(std::str::from_utf8(&self.0[self.1..self.1 + 4]).unwrap(), 16).unwrap();
                            self.1 += 4;
                            b.extend(char::from_u32(n).unwrap().to_string().bytes());
                        }
                        _ => b.push(e),
                    }
                }
                _ => b.push(c),
            }
        }
    }
    fn object(&mut self) -> Obj {
        let w = self.word();
        let x = match w.as_str() {
            "A" => text(&self.string()),
            "N" => {
                self.space();
                let a = self.1;
                while self.0[self.1] != b')' {
                    self.1 += 1;
                }
                Num(std::str::from_utf8(&self.0[a..self.1]).unwrap().trim().parse().unwrap())
            }
            "K" => seq(vec![text("CONST"), self.object()]),
            "S" | "PHI" => {
                let mut v = vec![];
                while self.space() && self.0[self.1] != b')' {
                    v.push(self.object());
                }
                seq(v)
            }
            _ => panic!("no call {w}"),
        };
        self.close();
        x
    }
}

/* ---- what a definition is made ---- */

/// What stands for a value: a place, what it is not, a constant, or a sequence of such.
#[derive(Clone)]
enum Val {
    At(usize),
    Not(Box<Val>),
    Is(Obj),
    Of(Vec<Val>),
}
use Val::*;

type F1 = fn(&Obj) -> Obj;
type F2 = fn(&Obj, &Obj) -> Obj;
type F3 = fn(Obj, &Obj, Obj) -> Obj;

enum Do {
    Sel(Val, usize),
    One(F1, Val),
    Two(F2, Val, Val),
    Three(F3, Val, Val, Val),
    Together(Vec<Val>),
    Call(Rc<Function>, Vec<Val>),
    Once(Rc<Function>),
    Host(usize, Vec<Val>),
    Apply(Val, Val),
    Same(Val),
}
enum Step {
    Set(usize, Do),
    If(Val, Vec<Step>, Vec<Step>),
    Return(Val),
    /// goes on with a part of the definition, with its arguments
    Go(usize, Vec<(usize, Val)>),
}
#[derive(Default)]
struct Code {
    places: usize,
    parts: Vec<Vec<Step>>,
}
pub struct Function {
    name: String,
    arity: usize,
    code: OnceCell<Code>,
    value: OnceCell<Obj>,
}

pub type Host = Box<dyn Fn(&[Obj]) -> Obj>;
#[derive(Default)]
pub struct Machine {
    defs: RefCell<HashMap<String, Obj>>,
    functions: RefCell<HashMap<(String, usize), Rc<Function>>>,
    hosts: Vec<(String, usize, Host)>,
}

fn truth(b: bool) -> Obj {
    Truth(b)
}
fn one(name: &str) -> Option<F1> {
    Some(match name {
        "length" => |x| Num(x.seq().len() as i64),
        "null" => |x| truth(x.seq().len() == 0),
        "atom" => |x| truth(!matches!(x, Seq(s) if s.len() > 0)),
        "tl" => o::tl,
        "reverse" => o::reverse,
        "size" => |x| Num(size(x)),
        "codes" => codes,
        "ofcodes" => ofcodes,
        "bytes" => bytes,
        "ofbytes" => ofbytes,
        "cells" => |_| none(),
        "values" => values,
        "id" => |x| x.clone(),
        "not" => |x| truth(!x.is()),
        _ => return None,
    })
}
fn two(name: &str) -> Option<F2> {
    Some(match name {
        "+" => |a, b| Num(a.num() + b.num()),
        "*" => |a, b| Num(a.num() * b.num()),
        "monus" => |a, b| Num((a.num() - b.num()).max(0)),
        "/" => |a, b| Num(if b.num() == 0 { 0 } else { a.num() / b.num() }),
        "mod" => |a, b| Num(if b.num() == 0 { a.num() } else { a.num() % b.num() }),
        "eq" => |a, b| truth(a == b),
        "lt" => |a, b| truth(less(a, b)),
        "le" => |a, b| truth(!less(b, a)),
        "apndl" => |a, b| apndl(a.clone(), b),
        "apndr" => |a, b| apndr(a, b.clone()),
        "cat" => cat,
        "implode" => |a, b| implode(a.str(), b),
        "split" => split,
        "has" => |a, b| truth(has(a, b)),
        "remove" => remove,
        _ => return None,
    })
}
fn three(name: &str) -> Option<F3> {
    Some(match name {
        "at" => |a, b, c| at(a, b, c.num()),
        "extract" => |a, b, c| extract(&a, b.num(), c.num()),
        "set" => |a, b, c| set(&a, b.num(), c),
        "sub" => |a, b, c| sub(&a, b.num(), c.num()),
        "fetch" => |a, b, c| fetch(a, b, &c),
        "store" => |a, b, c| store(&a, b.clone(), c),
        _ => return None,
    })
}
fn primitive(name: &str) -> bool {
    name == "apply" || one(name).is_some() || two(name).is_some() || three(name).is_some()
}

struct Writer<'a> {
    m: &'a Machine,
    name: &'a str,
    arity: usize,
    places: usize,
    /// the definition and its parts, each with where its arguments are
    parts: Vec<(String, usize, usize)>,
}
impl Writer<'_> {
    fn hold(&mut self, out: &mut Vec<Step>, d: Do) -> Val {
        self.places += 1;
        out.push(Step::Set(self.places - 1, d));
        At(self.places - 1)
    }
    fn part(&mut self, out: &mut Vec<Step>, v: &Val, i: usize) -> Val {
        match v {
            Of(s) => s.get(i).cloned().unwrap_or(Of(vec![])),
            Is(Seq(s)) => if i < s.len() { constant(s.get(i)) } else { Of(vec![]) },
            At(_) => self.hold(out, Do::Sel(v.clone(), i)),
            _ => Of(vec![]),
        }
    }
    fn operands(&mut self, out: &mut Vec<Step>, x: &Val, n: usize) -> Vec<Val> {
        match x {
            Of(s) => s.clone(),
            _ => (0..n).map(|i| self.part(out, x, i)).collect(),
        }
    }
    fn gen(&mut self, out: &mut Vec<Step>, f: &Obj, x: Val) -> Val {
        let s = match f {
            Num(n) => return self.part(out, &x, *n as usize - 1),
            Seq(s) => return self.form(out, &s.to_vec(), x),
            _ => f.str(),
        };
        // what is known of a sequence is not left to be done
        match (s, &x) {
            ("id", _) => return x,
            ("not", _) => return Not(Box::new(x)),
            ("length", Of(v)) => return Is(Num(v.len() as i64)),
            ("null", Of(v)) => return Is(Truth(v.is_empty())),
            ("tl", Of(v)) => return Of(v[1..].to_vec()),
            ("apply", _) => {
                let v = self.operands(out, &x, 2);
                return self.hold(out, Do::Apply(v[0].clone(), v[1].clone()));
            }
            _ => {}
        }
        if let Some(p) = one(s) {
            return self.hold(out, Do::One(p, x));
        }
        if let Some(p) = two(s) {
            let mut v = self.operands(out, &x, 2);
            let (b, a) = (v.pop().unwrap(), v.pop().unwrap());
            return match (s, a, b) {
                ("apndl", a, Of(mut w)) => {
                    w.insert(0, a);
                    Of(w)
                }
                ("apndr", Of(mut w), b) => {
                    w.push(b);
                    Of(w)
                }
                ("cat", Of(mut w), Of(u)) => {
                    w.extend(u);
                    Of(w)
                }
                ("implode", Is(Text(e)), Of(w)) if e.is_empty() => self.hold(out, Do::Together(w)),
                (_, a, b) => self.hold(out, Do::Two(p, a, b)),
            };
        }
        if let Some(p) = three(s) {
            let v = self.operands(out, &x, 3);
            return self.hold(out, Do::Three(p, v[0].clone(), v[1].clone(), v[2].clone()));
        }
        if let Some(i) = self.m.hosts.iter().position(|h| h.0 == s) {
            let n = self.m.hosts[i].1;
            let v = if n == 1 { vec![x] } else { self.operands(out, &x, n) };
            return self.hold(out, Do::Host(i, v));
        }
        let Of(v) = x else { panic!("{s} is applied to what is not known to be a sequence, in {}", self.name) };
        assert!(self.m.defs.borrow().contains_key(s), "nothing is defined as {s}, in {}", self.name);
        let g = self.m.function(s, v.len());
        self.hold(out, if v.is_empty() { Do::Once(g) } else { Do::Call(g, v) })
    }
    fn form(&mut self, out: &mut Vec<Step>, f: &[Obj], mut x: Val) -> Val {
        match f[0].str() {
            "CONST" => constant(f[1].clone()),
            "COMP" => {
                for g in f[1..].iter().rev() {
                    x = self.gen(out, g, x);
                }
                x
            }
            "CONS" => Of(f[1..].iter().map(|g| self.gen(out, g, x.clone())).collect()),
            "let" => {
                let x = self.bind(out, &f[1], x);
                self.gen(out, &f[2], x)
            }
            "COND" => {
                let c = self.gen(out, &f[1], x.clone());
                if let Is(c) = &c {
                    return self.gen(out, &f[if c.is() { 2 } else { 3 }], x);
                }
                let (mut a, mut b) = (vec![], vec![]);
                let (y, z) = (self.gen(&mut a, &f[2], x.clone()), self.gen(&mut b, &f[3], x));
                let r = self.joined(&mut a, &mut b, y, z);
                out.push(Step::If(c, a, b));
                r
            }
            _ => panic!("no form {}", f[0].show()),
        }
    }
    fn bind(&mut self, out: &mut Vec<Step>, e: &Obj, x: Val) -> Val {
        let v = self.gen(out, e, x.clone());
        let Of(mut s) = x else { panic!("`let` is applied to what is not known to be a sequence, in {}", self.name) };
        s.insert(0, v);
        Of(s)
    }
    /// One place for what two ways give, or one for each part where both give as many.
    fn joined(&mut self, a: &mut Vec<Step>, b: &mut Vec<Step>, y: Val, z: Val) -> Val {
        match (y, z) {
            (Of(p), Of(q)) if p.len() == q.len() => Of(p.into_iter().zip(q).map(|(y, z)| self.joined(a, b, y, z)).collect()),
            (y, z) => {
                let r = self.hold(a, Do::Same(y));
                b.push(Step::Set(self.places - 1, Do::Same(z)));
                r
            }
        }
    }
    /// What comes last. A definition there that is this one or a part of it is gone on with in place, so a loop of
    /// definitions needs no stack.
    fn last(&mut self, out: &mut Vec<Step>, f: &Obj, mut x: Val) {
        match f {
            Text(s) => {
                if let Of(v) = &x {
                    if &**s == self.name && v.len() == self.arity || s.strip_prefix(self.name).is_some_and(|r| r.starts_with('/')) {
                        let i = self.parts.iter().position(|p| *p.0 == **s).unwrap_or_else(|| {
                            self.parts.push((s.to_string(), self.places, v.len()));
                            self.places += v.len();
                            self.parts.len() - 1
                        });
                        let to = self.parts[i].1;
                        let moved = v.iter().enumerate().filter(|(j, v)| !matches!(v, At(k) if *k == to + j)).map(|(j, v)| (to + j, v.clone()));
                        return out.push(Step::Go(i, moved.collect()));
                    }
                }
            }
            Seq(s) => {
                let f = s.to_vec();
                match f[0].str() {
                    "COMP" => {
                        for g in f[2..].iter().rev() {
                            x = self.gen(out, g, x);
                        }
                        return self.last(out, &f[1], x);
                    }
                    "let" => {
                        let x = self.bind(out, &f[1], x);
                        return self.last(out, &f[2], x);
                    }
                    "COND" => {
                        let c = self.gen(out, &f[1], x.clone());
                        if let Is(c) = &c {
                            return self.last(out, &f[if c.is() { 2 } else { 3 }], x);
                        }
                        let (mut a, mut b) = (vec![], vec![]);
                        self.last(&mut a, &f[2], x.clone());
                        self.last(&mut b, &f[3], x);
                        return out.push(Step::If(c, a, b));
                    }
                    _ => {}
                }
            }
            _ => {}
        }
        let v = self.gen(out, f, x);
        out.push(Step::Return(v));
    }
}
fn constant(k: Obj) -> Val {
    match &k {
        Seq(s) if s.len() == 0 => Of(vec![]),
        _ => Is(k),
    }
}

impl Val {
    fn get(&self, p: &[Obj]) -> Obj {
        match self {
            At(i) => p[*i].clone(),
            Is(k) => k.clone(),
            Not(v) => Truth(!v.get(p).is()),
            Of(v) => seq(v.iter().map(|v| v.get(p)).collect()),
        }
    }
    fn is(&self, p: &[Obj]) -> bool {
        match self {
            At(i) => p[*i].is(),
            Not(v) => !v.is(p),
            _ => self.get(p).is(),
        }
    }
    fn on<R>(&self, p: &[Obj], f: impl FnOnce(&Obj) -> R) -> R {
        match self {
            At(i) => f(&p[*i]),
            Is(k) => f(k),
            _ => f(&self.get(p)),
        }
    }
}

enum Next {
    On,
    Done(Obj),
    Go(usize),
}

impl Machine {
    pub fn register(&mut self, name: &str, takes: usize, f: Host) {
        self.hosts.push((name.into(), takes, f));
    }
    /// The object that a text of the shared language says.
    pub fn object(text: &str) -> Obj {
        Reader(text.as_bytes(), 0).object()
    }
    pub fn load(&self, file: &str) {
        let mut r = Reader(file.as_bytes(), 0);
        while r.space() {
            r.word();
            let name = r.string();
            let x = r.object();
            r.close();
            self.defs.borrow_mut().insert(name, x);
        }
    }
    fn function(&self, name: &str, arity: usize) -> Rc<Function> {
        let make = || Rc::new(Function { name: name.into(), arity, code: OnceCell::new(), value: OnceCell::new() });
        self.functions.borrow_mut().entry((name.into(), arity)).or_insert_with(make).clone()
    }
    fn code<'a>(&self, f: &'a Function) -> &'a Code {
        f.code.get_or_init(|| {
            let mut w = Writer { m: self, name: &f.name, arity: f.arity, places: f.arity, parts: vec![(f.name.clone(), 0, f.arity)] };
            let mut parts = vec![];
            while parts.len() < w.parts.len() {
                let (name, at, n) = w.parts[parts.len()].clone();
                let args = Of((at..at + n).map(At).collect());
                let body = self.defs.borrow().get(&name).cloned();
                let mut out = vec![];
                match body {
                    Some(b) => w.last(&mut out, &b, args),
                    // a primitive's function is one that applies it
                    None if primitive(&name) => {
                        let v = w.gen(&mut out, &text(&name), if n == 1 { At(at) } else { args });
                        out.push(Step::Return(v));
                    }
                    None => panic!("nothing is defined as {name}"),
                }
                parts.push(out);
            }
            Code { places: w.places, parts }
        })
    }
    fn run(&self, f: &Function, args: impl Iterator<Item = Obj>) -> Obj {
        let c = self.code(f);
        let mut p = Vec::with_capacity(c.places);
        p.extend(args);
        p.resize(c.places, Num(0));
        let mut i = 0;
        loop {
            match self.steps(&c.parts[i], &mut p) {
                Next::Done(x) => return x,
                Next::Go(j) => i = j,
                Next::On => unreachable!(),
            }
        }
    }
    fn steps(&self, steps: &[Step], p: &mut Vec<Obj>) -> Next {
        for s in steps {
            match s {
                Step::Set(i, d) => p[*i] = self.value(d, p),
                Step::If(c, a, b) => match self.steps(if c.is(p) { a } else { b }, p) {
                    Next::On => {}
                    n => return n,
                },
                Step::Return(v) => {
                    return Next::Done(match v {
                        At(i) => std::mem::replace(&mut p[*i], Num(0)),
                        _ => v.get(p),
                    })
                }
                Step::Go(i, moved) => {
                    if let [(j, v)] = &moved[..] {
                        p[*j] = v.get(p);
                    } else {
                        let vs: Vec<Obj> = moved.iter().map(|(_, v)| v.get(p)).collect();
                        for ((j, _), v) in moved.iter().zip(vs) {
                            p[*j] = v;
                        }
                    }
                    return Next::Go(*i);
                }
            }
        }
        Next::On
    }
    fn value(&self, d: &Do, p: &[Obj]) -> Obj {
        match d {
            Do::Sel(v, i) => v.on(p, |x| x.seq().get(*i)),
            Do::One(f, v) => v.on(p, f),
            Do::Two(f, a, b) => a.on(p, |a| b.on(p, |b| f(a, b))),
            Do::Three(f, a, b, c) => b.on(p, |b| f(a.get(p), b, c.get(p))),
            Do::Together(v) => together(&v.iter().map(|v| v.get(p)).collect::<Vec<_>>()),
            Do::Call(f, v) => self.run(f, v.iter().map(|v| v.get(p))),
            Do::Once(f) => f.value.get().cloned().unwrap_or_else(|| {
                let x = self.run(f, std::iter::empty());
                f.value.get_or_init(|| x).clone()
            }),
            Do::Host(i, v) => (self.hosts[*i].2)(&v.iter().map(|v| v.get(p)).collect::<Vec<_>>()),
            Do::Apply(f, x) => self.apply(&f.get(p), &x.get(p)),
            Do::Same(v) => v.get(p),
        }
    }
    /// f:x, for a function that is an object: a definition or a primitive by its name, a selector, or one that waits for the
    /// rest of its arguments.
    pub fn apply(&self, f: &Obj, x: &Obj) -> Obj {
        match f {
            Num(n) => x.seq().get(*n as usize - 1),
            Seq(s) => {
                let o = s.to_vec();
                assert!(o[0].str() == "pap", "no function: {}", f.show());
                let v: Vec<Obj> = o[2..].iter().cloned().chain(x.items()).collect();
                self.run(&self.function(o[1].str(), v.len()), v.into_iter())
            }
            _ => {
                let v = x.items();
                self.run(&self.function(f.str(), v.len()), v.into_iter())
            }
        }
    }
}
