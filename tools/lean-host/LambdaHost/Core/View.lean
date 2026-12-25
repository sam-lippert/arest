import LambdaHost.Core.Menu
/-
WHAT A CALLER IS SHOWN. A representation is read from the store and then cut down to what the store grants the caller
(restrict_run): a page the caller may neither read nor, where it is a list, list is refused with nothing of it
(refused); of the pages an entity or the root leads to, only those the caller may list are shown (led); of an entity's
facts, one whose fact type is granted by a name of its own only to whom it is granted (told_); and of a list that may be
listed and whose entries may not be opened, the entries without their addresses (listed). Definition 8 of the paper asks
this of a control; it holds of what is read as well.
-/
namespace Core.Serve.Commands
open Mu Algebra Publication Reach

/-- A representation: its status and kind, the path it is of, the links from it, each a name with the address it leads
to, the roles it has, its facts, each a fact type with rows, and what may be done from it. -/
structure Rep where
  status : String
  kind : String
  path : List String
  links : List (String × List String)
  columns : List String
  facts : List (String × List (List String))
  actions : Obj

def linkO (l : String × List String) : Obj := .q [.a l.1, atoms l.2]
def factO (f : String × List (List String)) : Obj := .q [.a f.1, .q (f.2.map row)]

def Rep.fields (r : Rep) : List Obj := [.q [.a "status", .a r.status], .q [.a "kind", .a r.kind],
  .q [.a "path", atoms r.path], .q [.a "links", .q (r.links.map linkO)], .q [.a "columns", atoms r.columns],
  .q [.a "facts", .q (r.facts.map factO)], .q [.a "actions", r.actions]]

def Rep.obj (r : Rep) : Obj := .q r.fields

/-- Whether a list may be listed under one of its names: by a grant of listing, or, where nobody has one, of reading. -/
def Scope.lists (s : Scope) (names : List String) : Bool :=
  names.any s.list.contains || (!names.any s.listNamed.contains && names.any s.read.contains)

/-- The fact type a page repeats a column of, where the page is of one read from another role. -/
def columnOf (turned : List Bootstrap.Turned) (page : String) : String :=
  (((turned.filter (·.holder.isSome)).find? (·.name == page)).map (·.own)).getD ""

/-- Whether a page may be opened as far as the column it repeats goes: a fact type granted by a name of its own is read
only by whom it is granted. -/
def Scope.opens (s : Scope) (turned : List Bootstrap.Turned) (page : String) : Bool :=
  turned.isEmpty || (!s.readNamed.contains (columnOf turned page) || s.read.contains (columnOf turned page))

section
variable (stored tabs : Bootstrap.Tables) (turned : List Bootstrap.Turned) (tops : List (String × String))
  (writable : Bool)

/-- Whether a page may be led to. -/
def Scope.leads (s : Scope) (l : String × List String) : Bool :=
  s.lists (spelled tops (l.2.headD "") turned) && s.opens turned (l.2.headD "")

/-- Whether a page may be asked for: a list by a grant of listing, any other by one of reading. -/
def Scope.admits (s : Scope) (path : List String) : Bool :=
  let names := spelled tops (path.headD "") turned
  s.opens turned (path.headD "") &&
    if (levels tabs).contains (path.headD "", path.tail.length) then s.lists names else names.any s.read.contains

/-- A representation as a caller with a scope is shown it. -/
def Rep.shown (r : Rep) (s : Scope) : Rep := { r with
  links :=
    let links := if r.kind = "root" then stored.map fun t => (t.1, [t.1]) else r.links
    if r.kind = "root" ∨ r.kind = "item" then links.filter (s.leads turned tops)
    else if (levels tabs).contains (r.path.headD "", r.path.length) ||
      (spelled tops (r.path.headD "") turned).any s.read.contains then links
    else links.map fun l => (l.1, [])
  facts := if r.kind = "item" then r.facts.filter fun f => !s.readNamed.contains f.1 || s.read.contains f.1 else r.facts
  actions := if writable then r.actions else .q [] }

/-- What a caller gets who may not have the page. -/
def refused (path : List String) : Rep := ⟨"403", "error", path, [], [], [], .q []⟩

/-- What a caller is answered who asks for a path. -/
def answer (s : Scope) (path : List String) (r : Rep) : Rep :=
  if s.free then r
  else if path = [] ∨ s.admits tabs turned tops path = true then r.shown stored tabs turned tops writable s
  else refused path

/-! ## The program -/

/-- What a view needs of the app: few enough names to be found in an index. -/
structure Fits : Prop where
  names : FewNames tops turned
  columns : (turned.filter (·.holder.isSome)).length < 2 ^ 62
  levels : (levels tabs).length < 2 ^ 62

variable {stored tabs turned tops writable}

/-- A form applied to each member, and to each that passes a test. -/
theorem mapped_ev {α : Type} {f g : Form} {x : Obj} {enc out : α → Obj} {xs : List α}
    (hf : evF f x = some (.q (xs.map enc))) (hg : ∀ a ∈ xs, evF g (enc a) = some (out a)) :
    evF (.comp (.alpha g) f) x = some (.q (xs.map out)) := by
  rw [evF_comp, hf, Option.bind_some]
  exact each_ev hg

theorem kept_ev {α : Type} {p f g : Form} {x : Obj} {enc out : α → Obj} {b : α → Bool} {xs : List α}
    (hf : evF f x = some (.q (xs.map enc))) (hp : ∀ a ∈ xs, evF p (enc a) = some (tv (b a)))
    (hg : ∀ a ∈ xs.filter b, evF g (enc a) = some (out a)) :
    evF (.comp (.alpha g) (.comp (.filter p) f)) x = some (.q ((xs.filter b).map out)) :=
  mapped_ev (by rw [evF_comp, hf, Option.bind_some, filter_ev hp]) hg

section
variable (fit : Fits tabs turned tops) (s : Scope) {x : Obj}
include fit

theorem level_ev {f g : Form} {t : String} {n : Nat} (hf : evF f x = some (.a t)) (hg : evF g x = some (.n n)) :
    evF (.comp (.cond (.comp (.prim "null") (.prim "id")) (.const F) (.comp (.sel 2) (.sel 1)))
      (.comp (.prim "theta:at_key") (.pair (.pair f g) (.const (Sql.keyed ((levels tabs).map fun l =>
        .q [Resource.routeKey l.1 l.2, T])))))) x = some (tv ((levels tabs).contains (t, n))) := by
  refine (ev_indexed (levels tabs) (fun l => Resource.routeKey l.1 l.2) (fun _ => T) fit.levels (k := .q [.a t, .n n])
    (by rw [evF_pair, hf, hg]; rfl)).trans ?_
  have key : ∀ l : String × Nat, Obj.beq (Resource.routeKey l.1 l.2) (.q [.a t, .n n]) = (l == (t, n)) := by
    intro l
    rw [Bool.eq_iff_iff, DS.beq_iff, beq_iff_eq]
    simp [Resource.routeKey, Prod.ext_iff]
  simp only [key]
  cases hc : (levels tabs).contains (t, n) with
  | true =>
    have hm := List.contains_iff_mem.mp hc
    cases h : (levels tabs).find? fun l => l == (t, n) with
    | none => exact absurd (by simp) (List.find?_eq_none.mp h _ hm)
    | some _ => rfl
  | false =>
    rw [List.find?_eq_none.mpr fun l hl h => by
      rw [beq_iff_eq.mp h] at hl
      rw [List.contains_iff_mem.mpr hl] at hc; cases hc]
    rfl

theorem lists_ev {f g : Form} {names : List String} (hf : evF f x = some (atoms names)) (hg : evF g x = some s.obj) :
    evF (.comp (.prim "not") (.comp (.prim "and") (.pair (.comp (.prim "not") (.comp (.prim "not") (.comp (.prim "null")
      (.comp (.filter (.comp (.prim "member") (.pair (.sel 1) (.sel 2)))) (.comp (.prim "distr")
        (.pair f (.comp (.sel 10) g))))))) (.comp (.prim "not") (.comp (.prim "and") (.pair
          (.comp (.prim "not") (.comp (.prim "not") (.comp (.prim "null") (.comp (.filter (.comp (.prim "member")
            (.pair (.sel 1) (.sel 2)))) (.comp (.prim "distr") (.pair f (.comp (.sel 11) g)))))))
          (.comp (.prim "not") (.comp (.prim "null") (.comp (.filter (.comp (.prim "member")
            (.pair (.sel 1) (.sel 2)))) (.comp (.prim "distr") (.pair f (.comp (.sel 2) g))))))))))))
      x = some (tv (s.lists names)) :=
  ev_or (ev_shared hf (g := .comp (.sel 10) g) (ts := s.list) (by rw [evF_comp, hg]; rfl))
    (ev_and (ev_not (ev_shared hf (g := .comp (.sel 11) g) (ts := s.listNamed) (by rw [evF_comp, hg]; rfl)))
      (ev_shared hf (g := .comp (.sel 2) g) (ts := s.read) (by rw [evF_comp, hg]; rfl)))

theorem opens_ev {f g : Form} {t : String} (hf : evF f x = some (.a t)) (hg : evF g x = some s.obj) :
    evF (if turned.isEmpty then .const T else .comp (.prim "not") (.comp (.prim "and") (.pair (.comp (.prim "not")
      (.comp (.prim "not") (.comp (.prim "member") (.pair (.comp (.cond (.comp (.prim "null") (.prim "id"))
        (.const (.a "")) (.comp (.sel 2) (.sel 1))) (.comp (.prim "theta:at_key") (.pair f (.const (Sql.keyed
          ((turned.filter (·.holder.isSome)).map fun c => .q [.a c.name, .a c.own])))))) (.comp (.sel 4) g)))))
      (.comp (.prim "not") (.comp (.prim "member") (.pair (.comp (.cond (.comp (.prim "null") (.prim "id"))
        (.const (.a "")) (.comp (.sel 2) (.sel 1))) (.comp (.prim "theta:at_key") (.pair f (.const (Sql.keyed
          ((turned.filter (·.holder.isSome)).map fun c => .q [.a c.name, .a c.own])))))) (.comp (.sel 2) g)))))))
      x = some (tv (s.opens turned t)) := by
  unfold Scope.opens
  cases turned.isEmpty with
  | true => rfl
  | false =>
    have found : evF (.comp (.cond (.comp (.prim "null") (.prim "id")) (.const (.a "")) (.comp (.sel 2) (.sel 1)))
        (.comp (.prim "theta:at_key") (.pair f (.const (Sql.keyed ((turned.filter (·.holder.isSome)).map fun c =>
          .q [.a c.name, .a c.own])))))) x = some (.a (columnOf turned t)) := by
      refine (ev_indexed (turned.filter (·.holder.isSome)) (fun c => .a c.name) (fun c => .a c.own) fit.columns
        hf).trans ?_
      simp only [beq_atoms, columnOf]
      cases (turned.filter (·.holder.isSome)).find? (·.name == t) <;> rfl
    rw [ite_eq_right (by decide), Bool.false_or]
    exact ev_or (ev_not (ev_among found (g := .comp (.sel 4) g) (ss := s.readNamed) (by rw [evF_comp, hg]; rfl)))
      (ev_among found (g := .comp (.sel 2) g) (ss := s.read) (by rw [evF_comp, hg]; rfl))

end

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

/-- **A caller is shown what the store grants**, of whatever the reader reads. -/
theorem restrict_run (fit : Fits tabs turned tops) {read : Form} {db : Obj} {who : String} {path : List String}
    {more : List Obj} {s : Scope} {r : Rep}
    (scope : Ans defs reg (.prim "app:access") (.q [db, .a who, .q [.a "resource", .a (path.headD "")]]) s.obj)
    (reads : Ans defs reg read (.q [db, .a who, .q (atoms path :: more)]) r.obj)
    (addressed : ∀ l ∈ r.links, l.2 ≠ []) (placed : r.kind ≠ "root" → r.kind ≠ "item" → r.path ≠ []) :
    Ans defs reg (restrict stored tabs turned tops read writable) (.q [db, .a who, .q (atoms path :: more)])
      (.q [s.obj, (answer stored tabs turned tops writable s path r).obj]) := by
  let X := Obj.q [db, .a who, .q (atoms path :: more)]
  let Y := Obj.q [s.obj, X]
  let Z := Obj.q [s.obj, r.obj]
  have free : ∀ {x : Obj} {f : Form}, evF f x = some s.obj →
      evF (.comp (.prim "eq") (.pair (.comp (.sel 1) f) (.const (.a "T")))) x = some (tv s.free) := by
    intro x f hf
    rw [ev_equal (u := .a (if s.free then "T" else "F")) (v := .a "T") (by rw [evF_comp, hf]; rfl) rfl]
    cases s.free <;> rfl
  have empty_ : ∀ {x : Obj} {f : Form}, evF f x = some (atoms path) →
      evF (.comp (.prim "null") f) x = some (tv path.isEmpty) := by
    intro x f hf
    rw [evF_comp, hf, Option.bind_some, evF_prim, atoms, prim_null, List.isEmpty_map]
  have first : ∀ {x : Obj} {f : Form} {p : List String}, evF f x = some (atoms p) → p ≠ [] →
      evF (.comp (.sel 1) f) x = some (.a (p.headD "")) := by
    intro x f p hf hp
    rw [evF_comp, hf]
    cases p with
    | nil => exact absurd rfl hp
    | cons _ _ => rfl
  have page : evF (.cond (.comp (.prim "null") (argF 1)) (.const (.a "")) (.comp (.sel 1) (argF 1))) X =
      some (.a (path.headD "")) :=
    ev_cond (empty_ rfl) (fun he => by rw [List.isEmpty_iff.mp he]; rfl) fun he => first rfl (by simpa using he)
  have asked : Ans defs reg (.pair (.comp (.prim "app:access") (listF [dbF, .sel 2, .pair (.const (.a "resource"))
      (.cond (.comp (.prim "null") (argF 1)) (.const (.a "")) (.comp (.sel 1) (argF 1)))])) (.prim "id")) X Y :=
    .pair hd (.comp hd (.cons hd (.pure (v := db) hd rfl rfl) (.cons hd (.pure (v := .a who) hd rfl rfl)
      (.cons hd (.pair hd (.const hd) (.pure hd rfl page)) (.nil hd)))) scope) (.pure hd rfl (prim_id _))
  -- a representation cut down
  let v := r.shown stored tabs turned tops writable s
  have root : evF (.comp (.prim "eq") (.pair (.comp (.sel 2) (.comp (.sel 2) (.sel 2))) (.const (.a "root")))) Z =
      some (tv (decide (r.kind = "root"))) := (ev_equal (u := .a r.kind) rfl rfl).trans (by rw [beq_atoms]; rfl)
  have item : evF (.comp (.prim "eq") (.pair (.comp (.sel 2) (.comp (.sel 2) (.sel 2))) (.const (.a "item")))) Z =
      some (tv (decide (r.kind = "item"))) := (ev_equal (u := .a r.kind) rfl rfl).trans (by rw [beq_atoms]; rfl)
  let links := if r.kind = "root" then stored.map fun t => (t.1, [t.1]) else r.links
  have to_ : ∀ l ∈ links, l.2 ≠ [] := by
    intro l hl
    simp only [links] at hl
    split at hl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
      exact List.cons_ne_nil _ _
    · exact addressed l hl
  have links_ : evF (.cond (.comp (.prim "eq") (.pair (.comp (.sel 2) (.comp (.sel 2) (.sel 2))) (.const (.a "root"))))
      (Resource.collections (stored.map Prod.fst)) (.comp (.sel 2) (.comp (.sel 4) (.sel 2)))) Z =
        some (.q (links.map linkO)) := by
    refine ev_cond root (fun hr => ?_) fun hr => ?_
    · simp only [links, if_pos (of_decide_eq_true hr), Resource.collections, List.map_map]
      rfl
    · simp only [links, if_neg (of_decide_eq_false hr)]
      rfl
  have pair_ : ∀ {α : Type} {enc : α → Obj} {xs : List α} {f : Form}, evF f Z = some (.q (xs.map enc)) →
      evF (.comp (.prim "distl") (.pair (.sel 1) f)) Z = some (.q (xs.map fun a => .q [s.obj, enc a])) := by
    intro α enc xs f hf
    rw [evF_comp, evF_pair, hf, show evF (.sel 1) Z = some s.obj from rfl, Option.bind_some, Option.bind_some,
      Option.bind_some, evF_prim, prim_distl, List.map_map]
    rfl
  have cut : Ans defs reg (shownF stored tabs turned tops read writable) Y (if s.free then r else v).obj := by
    refine .comp hd (.pair hd (.pure (v := s.obj) hd rfl rfl) (.comp hd (.pure (v := X) hd rfl rfl) reads))
      (.when hd rfl (free (f := .sel 1) rfl) (fun hf => ?_) fun hf => ?_)
    · rw [show (if s.free then r else v) = r by rw [hf]; rfl]
      exact .pure hd rfl rfl
    rw [show (if s.free then r else v) = v by rw [hf]; rfl]
    refine .cons hd (.pure (v := .q [.a "status", .a r.status]) hd rfl rfl) (.cons hd (.pure
      (v := .q [.a "kind", .a r.kind]) hd rfl rfl) (.cons hd (.pure (v := .q [.a "path", atoms r.path]) hd rfl rfl)
        (.cons hd (.pair hd (.const hd) (.pure hd (by cases turned <;> rfl) ?_)) (.cons hd (.pure
          (v := .q [.a "columns", atoms r.columns]) hd rfl rfl) (.cons hd (.pair hd (.const hd) (.pure hd rfl ?_))
            (.cons hd ?_ (.nil hd)))))))
    · -- the links
      refine (ev_cond (v := .q (v.links.map linkO)) (ev_or root item) (fun hk => ?_) fun hk => ?_)
      · have hk : r.kind = "root" ∨ r.kind = "item" := by simpa using hk
        have : v.links = links.filter (s.leads turned tops) := by simp only [v, Rep.shown, if_pos hk]; rfl
        rw [this]
        refine kept_ev (pair_ links_) (b := s.leads turned tops) (fun l hl => ?_) fun _ _ => rfl
        have at_ := first (x := .q [s.obj, linkO l]) (f := .comp (.sel 2) (.sel 2)) rfl (to_ l hl)
        exact ev_and (lists_ev fit s (names_ev fit.names at_) rfl) (opens_ev fit s at_ rfl)
      · have hk : ¬(r.kind = "root" ∨ r.kind = "item") := by simpa using hk
        have hp := placed (fun h => hk (.inl h)) fun h => hk (.inr h)
        have at_ := first (x := Z) (f := .comp (.sel 2) (.comp (.sel 3) (.sel 2))) rfl hp
        have next := level_ev fit at_ (g := .comp (.prim "length") (.comp (.sel 2) (.comp (.sel 3) (.sel 2))))
          (n := r.path.length) (by
            rw [evF_comp, show evF (.comp (.sel 2) (.comp (.sel 3) (.sel 2))) Z = some (atoms r.path) from rfl,
              Option.bind_some, evF_prim, atoms, prim_length, List.length_map])
        refine ev_cond (ev_or next (ev_shared (names_ev fit.names at_) (ts := s.read) rfl)) (fun ho => ?_) fun ho => ?_
        · have : v.links = links := by simp only [v, Rep.shown, if_neg hk, ho, ite_true]; rfl
          rw [this]
          exact links_
        · have : v.links = links.map fun l => (l.1, []) := by
            simp only [v, Rep.shown, if_neg hk, ho, Bool.false_eq_true, ite_false]; rfl
          rw [this, List.map_map]
          exact mapped_ev links_ fun _ _ => rfl
    · -- the facts
      refine ev_cond (v := .q (v.facts.map factO)) item (fun hk => ?_) fun hk => ?_
      · have : v.facts = r.facts.filter fun f => !s.readNamed.contains f.1 || s.read.contains f.1 := by
          simp only [v, Rep.shown, if_pos (of_decide_eq_true hk)]
        rw [this]
        refine kept_ev (pair_ (enc := factO) (xs := r.facts) rfl)
          (b := fun f : String × List (List String) => !s.readNamed.contains f.1 || s.read.contains f.1)
          (fun f _ => ?_) fun _ _ => rfl
        exact ev_or (ev_not (ev_among (s := f.1) (ss := s.readNamed) rfl rfl))
            (ev_among (s := f.1) (ss := s.read) rfl rfl)
      · have : v.facts = r.facts := by simp only [v, Rep.shown, if_neg (of_decide_eq_false hk)]
        rw [this]
        rfl
    · -- what may be done
      cases writable with
      | true => exact .pure hd rfl rfl
      | false => exact .pure hd rfl rfl
  refine .comp hd asked (.pair hd (.pure (v := s.obj) hd rfl rfl)
      (.when hd rfl (empty_ (f := .comp (argF 1) (.sel 2)) rfl)
    (fun he => ?_) fun he => ?_))
  · have : answer stored tabs turned tops writable s path r = if s.free then r else v := by
      simp only [answer, List.isEmpty_iff.mp he, true_or, ite_true, v]
    rw [this]
    exact cut
  have hp : path ≠ [] := by simpa using he
  have at_ := first (x := Y) (f := .comp (argF 1) (.sel 2)) rfl hp
  have names := names_ev fit.names at_
  have admits : evF (.comp (.prim "and") (.pair _ (.cond _ _ _))) Y = some (tv (s.admits tabs turned tops path)) :=
    ev_and (opens_ev fit s at_ (g := .sel 1) rfl) (ev_cond (level_ev fit at_ (g := .comp (.prim "length")
        (.comp (.prim "tl") (.comp (argF 1) (.sel 2)))) (n := path.tail.length) (by
          obtain ⟨p, ps, rfl⟩ := List.exists_cons_of_ne_nil hp
          rw [evF_comp, show evF (.comp (.prim "tl") (.comp (argF 1) (.sel 2))) Y = some (atoms ps) from
            prim_tl (.a p) (ps.map .a), Option.bind_some, evF_prim, atoms, prim_length, List.length_map]
          rfl))
      (fun hl => by rw [hl, ite_eq_left rfl]; exact lists_ev fit s names (g := .sel 1) rfl)
      fun hl => by
        rw [hl, ite_eq_right (by decide)]
        exact ev_shared names (g := .comp (.sel 2) (.sel 1)) (ts := s.read) rfl)
  refine .when hd (by cases turned <;> rfl) (ev_or (free (f := .sel 1) rfl) admits) (fun ho => ?_) fun ho => ?_
  · have : answer stored tabs turned tops writable s path r = if s.free then r else v := by
      unfold answer
      split
      · rfl
      · rename_i hf
        rw [if_pos (.inr (by simpa [hf] using ho))]
    rw [this]
    exact cut
  · rw [Bool.or_eq_false_iff] at ho
    have : answer stored tabs turned tops writable s path r = refused path := by
      simp only [answer, ho.1, Bool.false_eq_true, ite_false, hp, ho.2, or_self]
    rw [this]
    exact .pure hd rfl rfl

end

/-! ## What that keeps from a caller -/

section
variable {s : Scope} {path : List String} {r : Rep}

/-- A page that a caller has no grant for is refused, with nothing of it. -/
theorem refused_of (governed : s.free = false) (named : path ≠ []) (no : s.admits tabs turned tops path = false) :
    answer stored tabs turned tops writable s path r = refused path := by
  simp [answer, governed, named, no]

/-- Of the pages that the root or an entity leads to a caller is shown those it may list. -/
theorem led (governed : s.free = false) (leads : r.kind = "root" ∨ r.kind = "item") :
    ∀ l ∈ (answer stored tabs turned tops writable s path r).links, s.leads turned tops l = true := by
  intro l hl
  simp only [answer, governed, Bool.false_eq_true, ite_false] at hl
  split at hl
  · simp only [Rep.shown, if_pos leads, List.mem_filter] at hl
    exact hl.2
  · cases hl

/-- Of an entity's facts one whose fact type is granted by a name of its own is shown to whom it is granted. -/
theorem told_ (governed : s.free = false) (item : r.kind = "item") :
    ∀ f ∈ (answer stored tabs turned tops writable s path r).facts, f ∈ r.facts ∧
      (f.1 ∈ s.readNamed → f.1 ∈ s.read) := by
  intro f hf
  simp only [answer, governed, Bool.false_eq_true, ite_false] at hf
  split at hf
  · simp only [Rep.shown, if_pos item, List.mem_filter, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_true_eq, decide_eq_false_iff_not] at hf
    exact ⟨hf.1, fun h => hf.2.resolve_left (absurd h)⟩
  · cases hf

end
end

/-- What is proved of what a caller is shown. -/
structure Viewing (reg : Reg) : Prop where
  view : ∀ stored tabs turned tops writable defs, type_of% (@restrict_run stored tabs turned tops writable defs reg)
  refuses : type_of% @refused_of
  leads : type_of% @led
  tells : type_of% @told_

theorem viewing (reg : Reg) : Viewing reg :=
  ⟨fun a b c d e defs => @restrict_run a b c d e defs reg, @refused_of, @led, @told_⟩

end Core.Serve.Commands
