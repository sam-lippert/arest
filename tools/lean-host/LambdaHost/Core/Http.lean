import LambdaHost.Core.Theta
/-
THE REQUESTS OF AN APP'S PAGES, AS LAMBDA/BASE READS THEM. A host reads HTTP and JSON and applies an app's verbs, and
writes what it is given. Which verb a request asks, the shape that its body must have and what is answered are said once,
by lambda/base's http: definitions (written_base), so every host answers alike.

The shape of a body is a Shape, and its test the form that Shape.form writes. The form says what the shape says of every
value, and has no answer only where the shape has none (Shape.form_fits). The shapes a request may have answer for every
value (total_submission, total_frame, total_panes, total_linked), so no body, however it is made, leaves one without an
answer.

What a request asks: a GET, the resource at its path (asked_read). A POST, what its name says, where its body has the
shape (asked_post): a submission, a frame or a step of the panes, and a frame whose address is a link that submits asks
that submission, drawn in the frame at the address that the link submits to (asked_link). Nothing else asks anything
(asked_else). What is answered: a resource under its own status, as the browser's page where one is accepted and the
status is one that a person may see (answered_read); what the app judged of a submission, as it is or by the screen that
says so (answered_submit, receipt_moved, receipt_edited); and any other verb's answer as it is (answered_else).
-/
DEFS_OF("../../../../lambda/base", "http:word", "http:width", "http:json", "http:wants", "http:paged",
  "http:submission", "http:frame", "http:panes", "http:linked", "http:moved", "http:submits", "http:follows",
  "http:asked", "http:receipt", "http:answered", "http:said", "json:get");
namespace Core
namespace Http
open Mu Algebra Theta

/-- What the body of a request may look like. -/
inductive Shape where
  /-- anything -/
  | any
  /-- an atom -/
  | text
  /-- this value -/
  | is (o : V)
  /-- what the definition of this name says of a text, and of no sequence -/
  | atom (name : String) (says : V → Bool)
  | non (s : Shape)
  | both (a b : Shape)
  | either (a b : Shape)
  /-- a sequence of n members -/
  | long (n : Nat)
  /-- its member at i fits -/
  | nth (i : Nat) (s : Shape)
  /-- a sequence, each of whose members fits -/
  | each (s : Shape)
  /-- a sequence whose members' firsts are each there once -/
  | apart

/-- Whether a value fits, ⊥ where a member is asked for that isn't there. -/
def Shape.fits : Shape → V → Option Bool
  | .any, _ => some true
  | .text, x => some (isAtomV x)
  | .is o, x => some (veq x o)
  | .atom _ says, x => some (says x)
  | .non s, x => (s.fits x).map (!·)
  | .both a b, x => (a.fits x).bind fun h => if h then b.fits x else some false
  | .either a b, x => (a.fits x).bind fun h => if h then some true else b.fits x
  | .long n, .q xs => some (xs.size == n)
  | .long _, _ => some false
  | .nth i s, x => (select (m := Except String) i x).toOption.bind s.fits
  | .each s, .q xs => (xs.toList.mapM s.fits).map (·.all id)
  | .each _, _ => some false
  | .apart, .q xs => (xs.toList.mapM fun x => (select (m := Except String) 1 x).toOption).map fun ks =>
      ks.all fun k => (ks.filter (veq k)).length == 1
  | .apart, _ => some false

private def co (fs : List V) : V := .q (.s "COMP" :: fs).toArray
private def cs (fs : List V) : V := .q (.s "CONS" :: fs).toArray
private def k (c : V) : V := .q #[.s "CONST", c]
private def if_ (p f g : V) : V := .q #[.s "COND", p, f, g]
private def same (f : V) (o : V) : V := co [.s "eq", cs [f, k o]]

/-- The test, as lambda writes it. -/
def Shape.form : Shape → V
  | .any => k (.s "T")
  | .text => .s "atom"
  | .is o => same (.s "id") o
  | .atom name _ => .s name
  | .non s => co [.s "not", s.form]
  | .both a b => if_ a.form b.form (k (.s "F"))
  | .either a b => if_ a.form (k (.s "T")) b.form
  | .long n => if_ (.s "atom") (k (.s "F")) (same (.s "length") (.n n))
  | .nth i s => co [s.form, .n i]
  | .each s => if_ (.s "atom") (k (.s "F")) (co [.s "fp:and_all", .q #[.s "ALPHA", s.form]])
  | .apart => if_ (.s "atom") (k (.s "F")) (co [.s "fp:and_all", .q #[.s "ALPHA", same (co [.s "length", filterV (.s "eq"), .s "distl"]) (.n 1)], .s "distr", cs [.s "id", .s "id"], .q #[.s "ALPHA", .n 1]])

/-- The definitions that a shape names answer what it says of them. -/
def Shape.Named (defs : Defs) (reg : Reg) : Shape → Prop
  | .atom name says => ∀ x, Den defs reg (.s name) x = some (Mu.tv (says x))
  | .non s | .nth _ s | .each s => s.Named defs reg
  | .both a b | .either a b => a.Named defs reg ∧ b.Named defs reg
  | _ => True

section shapes
variable {defs : Defs} {reg : Reg} (hd : ThetaDefs defs)
include hd

/-- The test in lambda answers what the shape says, and ⊥ just where it does. -/
theorem Shape.form_fits : ∀ (s : Shape), s.Named defs reg → ∀ x, Den defs reg s.form x = (s.fits x).map Mu.tv
  | .any, _, x => eK hd.base _ _
  | .text, _, x => Den_atom hd.toDedupDefs x
  | .is o, _, x => by
    simp only [form, same, co, cs, k, fits, eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eId hd.base,
      eK hd.base, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
    exact Den_eq_v hd.toDedupDefs _ _
  | .atom name says, h, x => h x
  | .non s, h, x => by
    simp only [form, co, fits, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, form_fits s h x]
    cases s.fits x with
    | none => rfl
    | some b => exact Den_not_v hd.toDedupDefs b
  | .both a b, h, x => by
    simp only [form, if_, k, fits, eIf hd.base, form_fits a h.1 x]
    cases a.fits x with
    | none => rfl
    | some p => cases p <;> simp [isT_tv, form_fits b h.2 x, eK hd.base]; rfl
  | .either a b, h, x => by
    simp only [form, if_, k, fits, eIf hd.base, form_fits a h.1 x]
    cases a.fits x with
    | none => rfl
    | some p => cases p <;> simp [isT_tv, form_fits b h.2 x, eK hd.base]; rfl
  | .long n, _, x => by
    simp only [form, if_, k]
    rw [Den_shape hd]
    cases x with
    | q xs =>
      obtain ⟨xs⟩ := xs
      simp only [isAtomV, Bool.false_eq_true, ite_false, same, co, cs, k, eC hd.base, compL, eS hd.base, List.mapM_cons,
        List.mapM_nil, eK hd.base, Den_length_v hd.toDedupDefs, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.map_some, Den_eq_v hd.toDedupDefs, fits, veq]
      congr 2
      rw [Bool.eq_iff_iff]
      simp only [List.size_toArray, beq_iff_eq]
      omega
    | _ => rfl
  | .nth i s, h, x => by
    simp only [form, co, fits, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, eN]
    cases (select (m := Except String) i x).toOption with
    | none => rfl
    | some y => exact form_fits s h y
  | .each s, h, x => by
    simp only [form, if_, k]
    rw [Den_shape hd]
    cases x with
    | q xs =>
      obtain ⟨xs⟩ := xs
      have : (xs.mapM (Den defs reg s.form)) = (xs.mapM s.fits).map (·.map Mu.tv) := by
        induction xs with
        | nil => rfl
        | cons y xs ih =>
          simp only [List.mapM_cons, form_fits s h y, ih, Option.pure_def, Option.bind_eq_bind]
          cases s.fits y <;> cases xs.mapM s.fits <;> rfl
      simp only [isAtomV, Bool.false_eq_true, ite_false, co, eC hd.base, compL, eA hd.base, Option.bind_eq_bind,
        Option.bind_some, fits, this]
      cases xs.mapM s.fits with
      | none => rfl
      | some bs => exact Den_all hd bs
    | _ => rfl
  | .apart, _, x => by
    simp only [form, if_, k]
    rw [Den_shape hd]
    cases x with
    | q xs =>
      obtain ⟨xs⟩ := xs
      have firsts : (xs.mapM (Den defs reg (.n 1))) = xs.mapM fun x => (select (m := Except String) 1 x).toOption := by
        congr 1
        funext x
        exact eN 1 x
      have once : ∀ ks : List V, ∀ y ∈ ks, Den defs reg (same (co [.s "length", filterV (.s "eq"), .s "distl"]) (.n 1))
          (.q #[y, .q ks.toArray]) = some (Mu.tv ((ks.filter (veq y)).length == 1)) := fun ks y _ => by
        have kept := Den_filter hd (reg := reg) (.s "eq") (fun z => V.q #[y, z]) (veq y) ks fun z _ => Den_eq_v hd.toDedupDefs y z
        simp only [same, co, cs, Http.k, eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base,
          Den_distl_v hd.toDedupDefs, kept, Den_length_v hd.toDedupDefs, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some, Option.map_some, Den_eq_v hd.toDedupDefs, veq, List.length_map]
        congr 2
        rw [Bool.eq_iff_iff]
        simp only [beq_iff_eq]
        omega
      simp only [isAtomV, Bool.false_eq_true, ite_false, co, cs, eC hd.base, compL, eA hd.base, Option.bind_eq_bind,
        Option.bind_some, firsts, fits]
      cases xs.mapM fun x => (select (m := Except String) 1 x).toOption with
      | none => rfl
      | some ks =>
        have all := Den_alpha hd (reg := reg) _ (fun y => V.q #[y, .q ks.toArray]) _ ks (once ks)
        have said := Den_all hd (reg := reg) (ks.map fun y => (ks.filter (veq y)).length == 1)
        simp only [List.map_map] at said
        simp only [Option.map_some, Option.bind_some, eS hd.base, List.mapM_cons, List.mapM_nil, eId hd.base,
          Option.pure_def, Option.bind_eq_bind, Den_distr_v hd.toDedupDefs]
        refine (congrArg (Option.bind · _) all).trans ?_
        refine said.trans ?_
        rw [List.all_map]
        rfl
    | _ => rfl
end shapes

/-! ### The shapes -/

/-- The members of a sequence from its i-th on, each of its own shape. -/
def members : Nat → List Shape → Shape
  | _, [] => .any
  | i, [s] => .nth i s
  | i, s :: r => .both (.nth i s) (members (i + 1) r)

/-- A sequence of as many members as there are shapes, each of its own. -/
def tuple (l : List Shape) : Shape := .both (.long l.length) (members 1 l)

/-- A shape that answers of every value, so that no body sent can make the test itself fail. -/
def Shape.Total (s : Shape) : Prop := ∀ x, (s.fits x).isSome = true

/-- What a shape answers where it answers. -/
def Shape.says (s : Shape) (x : V) : Bool := (s.fits x).getD false

theorem Shape.Total.fits {s : Shape} (h : s.Total) (x : V) : s.fits x = some (s.says x) := by
  have := h x
  unfold Shape.says
  cases e : s.fits x <;> simp_all

theorem nth_fits (i : Nat) (s : Shape) (x : V) :
    (Shape.nth i s).fits x = (select (m := Except String) i x).toOption.bind s.fits := by simp only [Shape.fits]
theorem both_fits (a b : Shape) (x : V) :
    (Shape.both a b).fits x = (a.fits x).bind fun h => if h then b.fits x else some false := by simp only [Shape.fits]
theorem either_fits (a b : Shape) (x : V) :
    (Shape.either a b).fits x = (a.fits x).bind fun h => if h then some true else b.fits x := by simp only [Shape.fits]

theorem total_any : Shape.any.Total := fun _ => rfl
theorem total_text : Shape.text.Total := fun _ => rfl
theorem total_is (o : V) : (Shape.is o).Total := fun _ => rfl
theorem total_atom (n : String) (f : V → Bool) : (Shape.atom n f).Total := fun _ => rfl
theorem total_long (n : Nat) : (Shape.long n).Total := fun x => by cases x <;> rfl
theorem total_non {s : Shape} (h : s.Total) : (Shape.non s).Total := fun x => by simp [Shape.fits, h.fits x]
theorem total_both {a b : Shape} (ha : a.Total) (hb : b.Total) : (Shape.both a b).Total := fun x => by
  simp only [Shape.fits, ha.fits x, Option.bind_some]
  split
  · exact hb x
  · rfl
theorem total_either {a b : Shape} (ha : a.Total) (hb : b.Total) : (Shape.either a b).Total := fun x => by
  simp only [Shape.fits, ha.fits x, Option.bind_some]
  split
  · rfl
  · exact hb x

theorem each_fits {s : Shape} (h : s.Total) (xs : List V) : xs.mapM s.fits = some (xs.map s.says) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, h.fits x, ih]

theorem total_each {s : Shape} (h : s.Total) : (Shape.each s).Total := fun x => by
  cases x with
  | q xs => simp [Shape.fits, each_fits h]
  | _ => rfl

/-- What the shape of a sequence's members says: as many members as shapes, each as its own shape says. -/
def eachOf : List Shape → List V → Bool
  | [], [] => true
  | s :: ss, v :: vs => s.says v && eachOf ss vs
  | _, _ => false

theorem select_at (before : List V) (v : V) (after : List V) :
    (select (m := Except String) ((before.length + 1 : Nat) : Int) (.q (before ++ v :: after).toArray)).toOption = some v := by
  have := select_list (before ++ v :: after) before.length (by simp)
  simpa using this

theorem eachOf_length : ∀ (ss : List Shape) (vs : List V), vs.length ≠ ss.length → eachOf ss vs = false
  | [], [], h => absurd rfl h
  | [], _ :: _, _ | _ :: _, [], _ => rfl
  | s :: ss, v :: vs, h => by simp [eachOf, eachOf_length ss vs (by simpa using h)]

theorem members_fits : ∀ (ss : List Shape), (∀ s ∈ ss, s.Total) → ∀ (before vs : List V), vs.length = ss.length →
    (members (before.length + 1) ss).fits (.q (before ++ vs).toArray) = some (eachOf ss vs)
  | [], _, _, [], _ => rfl
  | [s], h, before, [v], _ => by
    have pick : (select (m := Except String) ((before.length + 1 : Nat) : Int) (.q (before ++ [v]).toArray)).toOption = some v :=
      select_at before v []
    simp only [members, Shape.fits, pick, Option.bind_some, (h s (by simp)).fits v, eachOf, Bool.and_true]
  | s :: s' :: ss, h, before, v :: vs, e => by
    have pick : (select (m := Except String) ((before.length + 1 : Nat) : Int) (.q (before ++ v :: vs).toArray)).toOption = some v :=
      select_at before v vs
    have rest := members_fits (s' :: ss) (fun t ht => h t (List.mem_cons_of_mem _ ht)) (before ++ [v]) vs (by simpa using e)
    simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc, List.cons_append, List.nil_append] at rest
    simp only [members, Shape.fits, pick, Option.bind_some, (h s (by simp)).fits v, eachOf]
    cases s.says v
    · simp
    · simpa [eachOf] using rest

theorem tuple_fits (ss : List Shape) (h : ∀ s ∈ ss, s.Total) (x : V) :
    (tuple ss).fits x = some (match x with | .q vs => eachOf ss vs.toList | _ => false) := by
  cases x with
  | q vs =>
    obtain ⟨vs⟩ := vs
    simp only [tuple, Shape.fits, Option.bind_some]
    by_cases e : vs.length = ss.length
    · have := members_fits ss h [] vs e
      simp only [List.length_nil, Nat.zero_add, List.nil_append] at this
      simp [e, this]
    · have : eachOf ss vs = false := eachOf_length ss vs e
      simp [e, this]
  | _ => rfl

theorem total_tuple {ss : List Shape} (h : ∀ s ∈ ss, s.Total) : (tuple ss).Total := fun x => by simp [tuple_fits ss h x]

def letters (l : List Char) : Obj := .q (l.map fun c => .a (String.singleton c))

/-- An atom as its text. -/
def shown : V → String
  | .s t => t
  | .n i => toString i
  | .q _ => ""

/-- The ten digits. -/
def digits : List Char := ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9']

/-- A text that says something. -/
def wordy (x : V) : Bool :=
  isAtomV x && !(shown x).toList.all fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- The numeral of a whole number from 1 to 65535. -/
def wide (x : V) : Bool :=
  let cs := (shown x).toList
  isAtomV x && cs.all (fun c => digits.contains c) && cs != [] && cs.head? != some '0' &&
    (cs.length < 5 || cs.length == 5 && compare (shown x) "65535" != .gt)

def phi : V := .q #[]
def word : Shape := .atom "http:word" wordy
def width : Shape := .atom "http:width" wide
def filled : Shape := .both .text (.non (.is (.s "")))
def flag : Shape := .either (.is (.s "T")) (.is (.s "F"))
def list (s : Shape) : Shape := .both (.each s) (.non (.is phi))
def pairs (v : Shape) : Shape := .each (tuple [word, v])

/-- ⟨collection, id, transition, fields⟩, or ⟨path, operation, witness, fields⟩. -/
def submission : Shape :=
  .either (tuple [list word, word, pairs .text, pairs .text]) (tuple [word, word, word, pairs word])

/-- ⟨stacks, address, widths, registered, defaults, from⟩, and the app where the frame names one. A link back to the
root carries the empty address inside the link. -/
def frame : Shape :=
  let w := tuple [filled, width]
  let five := [.each .any, .either (tuple [.is phi]) (.each filled), .either (tuple [w]) (tuple [w, w]), .each .text, .each .any]
  let from_ := Shape.either .text (.is phi)
  .either (tuple (five ++ [from_])) (tuple (five ++ [from_, from_]))

def pane : Shape :=
  .either (tuple [.is (.s "master"), .text]) (tuple [.either (.is (.s "detail")) (.is (.s "popover")), .is (.s "")])
def entry : Shape := tuple [word, .each word, flag]

/-- ⟨tab, slots, operation, to, key, entry, own, vetoes⟩. -/
def panes : Shape :=
  let of := fun (op e : Shape) =>
    tuple [.text, .each (tuple [pane, .each entry]), op, .text, .text, e, flag, .each (tuple [pane, entry])]
  .both (.either (of word entry) (of (.both word (.non (.is (.s "show")))) (.is phi))) (.nth 2 .apart)

/-- A frame whose address is a link that submits, ⟨submit, collection or path, id or operation, transition or witness⟩,
and then the fields. -/
def linked : Shape :=
  .both (.either (.long 6) (.long 7)) (.nth 2 (.both (list .any) (.nth 1 (tuple [.is (.s "submit"), .any, .any, .any]))))

/-! ### The definitions -/

private def refuse (status : String) : V := k (.q #[.s status])

/-- Over ⟨type, arguments, frame⟩: a submission, which comes as JSON alone. -/
def submitsF : V :=
  if_ (co [.s "http:json", .n 1]) (if_ (co [.s "http:submission", .n 2]) (cs [k (.s "submit"), .n 2, .n 3, k (.s "405")])
    (refuse "400")) (refuse "415")

/-- Over a frame whose address is a link that submits: the frame with the address of what the link submits to. -/
def movedF : V :=
  let to := co [.n 2, .n 1, .n 2]
  co [.s "apndl", cs [.n 1, co [.s "apndl", cs [if_ (co [.s "atom", to]) (cs [to, co [.n 3, .n 1, .n 2]]) to, co [.s "tl", .s "tl"]]]]]

/-- Over ⟨method, path, type, body⟩, the body such a frame: its submission. -/
def followsF : V :=
  let link := fun (i : Int) => co [.n i, .n 1, .n 2, .n 4]
  let moved := co [.s "http:moved", .n 4]
  if_ (co [.s "http:frame", moved]) (co [.s "http:submits", cs [.n 3, cs [link 2, link 3, link 4, co [.s "tl", .n 2, .n 4]],
    cs [moved]]]) (refuse "400")

private def reads (verb shape : String) : V :=
  if_ (co [.s shape, .n 4]) (cs [k (.s verb), .n 4, k phi, k (.s "404")]) (refuse "400")

/-- Over ⟨method, path, type, body⟩: ⟨verb, arguments, frame, status⟩, the verb that the request asks, the frame that its
answer is drawn in or none, and the status where the App has no such verb; or ⟨status⟩, which refuses it. -/
def askedF : V :=
  let goes := fun (name : String) => same (.n 2) (.q #[.s name])
  if_ (same (.n 1) (.s "GET")) (cs [k (.s "resource"), cs [.n 2], k phi, k (.s "404")])
    (if_ (same (.n 1) (.s "POST"))
      (if_ (goes "submit") (co [.s "http:submits", cs [.n 3, .n 4, k phi]])
        (if_ (goes "navigate") (if_ (co [.s "http:linked", .n 4]) (.s "http:follows") (reads "navigate" "http:frame"))
          (if_ (goes "panes") (reads "panes" "http:panes") (refuse "405"))))
      (refuse "405"))

/-- Over ⟨⟨a tag, rows⟩, a name⟩: the value of the first row that has the name, and the empty sequence where none has. -/
def getF : V :=
  co [if_ (.s "null") (.s "id") (.n 1), .s "theta:flatten",
    .q #[.s "ALPHA", if_ (co [.s "eq", cs [co [.n 1, .n 1], .n 2]]) (cs [co [.n 2, .n 1]]) (k phi)],
    .s "distr", cs [co [.n 2, .n 1], .n 2]]

/-- The same over the rows alone, which a verb answers. -/
def saidF : V := co [.s "json:get", cs [cs [k phi, .n 1], .n 2]]

/-- Over the same operand as answeredF, a submission's: the frame with the address that the answer says, where an
entity was edited, and what became of the submission. -/
def receiptF : V :=
  let said := fun (name : String) => co [.s "http:said", cs [.n 5, k (.s name)]]
  let arg := fun (i : Int) => co [.n i, .n 2, .n 4]
  let frame := co [.n 1, .n 3, .n 4]
  if_ (co [.s "atom", arg 1])
    (cs [.n 1, .n 2, frame, cs [said "outcome", arg 3, said "details"], .n 5])
    (cs [.n 1, .n 2, co [.s "apndl", cs [co [.n 1, frame], co [.s "apndl", cs [said "path", co [.s "tl", .s "tl", frame]]]]],
      cs [said "outcome", arg 2, said "details", k (.s "crud"), arg 3], .n 5])

/-- Over ⟨database, caller, the types accepted, what was asked, what the verb answered⟩: ⟨status, kind, value⟩. The value
is written as JSON, by its names where the kind is object, and the kind page is the browser's own. -/
def answeredF : V :=
  let status := co [.s "http:said", cs [.n 5, k (.s "status")]]
  let among := fun (l : List String) => co [.s "theta:member", cs [status, k (Obj.q (l.map .a)).toV]]
  let verb := fun (name : String) => same (co [.n 1, .n 4]) (.s name)
  let object := cs [status, k (.s "object"), .n 5]
  if_ (verb "resource")
    (if_ (co [.s "http:paged", cs [.n 3, status]]) (cs [status, k (.s "page"), k phi]) object)
    (if_ (verb "submit")
      (if_ (among ["200", "409", "422"]) (if_ (co [.s "null", .n 3, .n 4]) object
          (cs [status, k (.s "value"), co [.s "verb:navigate", .s "http:receipt"]]))
        (k (.q #[.s "500", .s "object", .q #[.q #[.s "status", .s "500"]]])))
      (cs [k (.s "200"), k (.s "value"), .n 5]))

private def typed (c : String) : V := co [.q #[.s "ALPHA", .s "text:words"], .s "text:pieces", cs [k (.s c), .s "id"]]

/-- Whether a content type is JSON's, whatever its parameters. -/
def jsonF : V := co [same (.s "id") (.q #[.s "application/json"]), .n 1, typed ";"]

/-- Whether a header of accepted types takes a page: it names HTML, and not at the quality of nothing. -/
def wantsF : V :=
  let none_ := k (.q (["q=0", "q=0.", "q=0.0", "q=0.00", "q=0.000"].map fun q => V.q #[.s q]).toArray)
  let html := if_ (same (.n 1) (.q #[.s "text/html"]))
    (co [.s "not", .s "fp:or_all", .q #[.s "ALPHA", co [.s "theta:member", cs [.s "id", none_]]]]) (k (.s "F"))
  co [.s "fp:or_all", .q #[.s "ALPHA", co [html, typed ";"]], .s "text:pieces", cs [k (.s ","), .s "id"]]

/-- Over ⟨the types accepted, a resource's status⟩: whether the browser's page is answered. What may not be read, or is not
there, is a page too: it says so, and a person can sign in on it. -/
def pagedF : V :=
  if_ (co [.s "theta:member", cs [.n 2, k (Obj.q (["200", "401", "403", "404"].map .a)).toV]]) (co [.s "http:wants", .n 1]) (k (.s "F"))

private def spelt : V := co [.s "implode", cs [k (.s ""), cs [.s "id"]]]
def wordF : V := if_ (.s "atom") (co [.s "not", .s "theta:subset", cs [co [.s "chars", spelt], k (letters [' ', '\t', '\n', '\r']).toV]]) (k (.s "F"))
def widthF : V :=
  let size := co [.s "length", .s "chars"]
  let rest := if_ (same size (.n 0)) (k (.s "F")) (if_ (same (co [.n 1, .s "chars"]) (.s "0")) (k (.s "F"))
    (if_ (co [.s "theta:member", cs [size, k (Obj.q [.n 1, .n 2, .n 3, .n 4]).toV]]) (k (.s "T"))
      (if_ (same size (.n 5)) (co [.s "le", cs [.s "id", k (.s "65535")]]) (k (.s "F")))))
  if_ (.s "atom") (co [if_ (co [.s "theta:subset", cs [.s "chars", k (letters digits).toV]]) rest (k (.s "F")), spelt]) (k (.s "F"))

/-- What lambda/base holds of them. -/
def written : List (String × V) :=
  [("http:word", wordF), ("http:width", widthF), ("http:json", jsonF), ("http:wants", wantsF),
   ("http:paged", pagedF), ("http:submission", submission.form), ("http:frame", frame.form),
   ("http:panes", panes.form), ("http:linked", linked.form), ("http:moved", movedF), ("http:submits", submitsF),
   ("http:follows", followsF), ("http:asked", askedF), ("http:receipt", receiptF), ("http:answered", answeredF),
   ("http:said", saidF), ("json:get", getF)]

/-- Each of them is what lambda/base writes. -/
theorem written_base : written =
  [("http:word", L.«http:word»), ("http:width", L.«http:width»), ("http:json", L.«http:json»),
   ("http:wants", L.«http:wants»), ("http:paged", L.«http:paged»), ("http:submission", L.«http:submission»),
   ("http:frame", L.«http:frame»), ("http:panes", L.«http:panes»), ("http:linked", L.«http:linked»),
   ("http:moved", L.«http:moved»), ("http:submits", L.«http:submits»), ("http:follows", L.«http:follows»),
   ("http:asked", L.«http:asked»), ("http:receipt", L.«http:receipt»), ("http:answered", L.«http:answered»),
   ("http:said", L.«http:said»), ("json:get", L.«json:get»)] := rfl

/-! ### What they answer -/

/-- The definitions as lambda/base writes them, and what they are written with. -/
structure HttpDefs (defs : Defs) : Prop extends ThetaDefs defs where
  held : ∀ d ∈ written, defs[d.1]? = some d.2

section answers
variable {defs : Defs} {reg : Reg} (hd : HttpDefs defs)
include hd

theorem Den_http {n : String} {f : V} (h : (n, f) ∈ written) (x : V) : Den defs reg (.s n) x = Den defs reg f x := by
  rw [Den_def defs reg (hd.held _ h)]

theorem Den_spelt (x : V) (h : isAtomV x = true) : Den defs reg spelt x = some (.s (shown x)) := by
  simp only [spelt, co, cs, k, eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, eId hd.base,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  rw [eP hd.implode (by decide)]
  cases x with
  | q _ => cases h
  | s t => simp [primOr, Mu.prim, Mu.pair, Mu.seq, shown]
  | n i => simp [primOr, Mu.prim, Mu.pair, Mu.seq, shown]

theorem Den_letters (t : String) (S : List Char) :
    Den defs reg (co [.s "theta:subset", cs [.s "chars", k (letters S).toV]]) (.s t) =
      some (Mu.tv (t.toList.all fun c => S.contains c)) := by
  have hc : Den defs reg (.s "chars") (.s t) = some (letters t.toList).toV := Den_chars_obj hd.toBaseDefs t
  have hs := Den_subset hd.toThetaDefs (reg := reg) (t.toList.map fun c => .a (String.singleton c))
    (S.map fun c => .a (String.singleton c))
  simp only [co, cs, k, eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, hc,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  refine Eq.trans ?_ (hs.trans ?_)
  · rfl
  · congr 2
    simp only [subB, List.all_map]
    congr 1
    funext c
    simp only [Function.comp, List.any_map]
    induction S with
    | nil => rfl
    | cons s S ih =>
      rw [List.any_cons, List.contains_cons, ih (hs := Den_subset hd.toThetaDefs _ _)]
      congr 1
      show (String.singleton c == String.singleton s) = _
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq]
      exact ⟨fun h => by simpa using congrArg String.toList h, fun h => by rw [h]⟩

theorem Den_word (x : V) : Den defs reg (.s "http:word") x = some (Mu.tv (wordy x)) := by
  rw [Den_http hd (f := wordF) (by simp only [written]; exact List.mem_cons_self)]
  simp only [wordF, if_]
  rw [eIf hd.base, Den_atom hd.toDedupDefs, Option.bind_some, isT_tv]
  cases h : isAtomV x
  · simp only [Bool.false_eq_true, ite_false, k, eK hd.base, wordy, h, Bool.false_and]; rfl
  · simp only [ite_true, wordy, h, Bool.true_and]
    have said := Den_letters hd (reg := reg) (shown x) [' ', '\t', '\n', '\r']
    have chars : ∀ y, Den defs reg (co [.s "chars", spelt]) y = (Den defs reg spelt y).bind (Den defs reg (.s "chars")) :=
      fun y => by simp only [co, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some]
    simp only [co, cs, k, eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some, Option.map_some] at said
    have : Den defs reg (co [.s "not", .s "theta:subset", cs [co [.s "chars", spelt], k (letters [' ', '\t', '\n', '\r']).toV]]) x =
        (some (Mu.tv ((shown x).toList.all fun c => [' ', '\t', '\n', '\r'].contains c))).bind (Den defs reg (.s "not")) := by
      rw [← said]
      rw [co, eC hd.base]
      simp only [cs, k, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, chars, Den_spelt hd x h, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, Option.map_some]
    rw [this, Option.bind_some, Den_not_v hd.toDedupDefs]
    congr 4
    funext c
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_assoc]

/-- A test of a value against a constant. -/
theorem Den_same {f x v : V} (h : Den defs reg f x = some v) (o : V) : Den defs reg (same f o) x = some (Mu.tv (veq v o)) := by
  simp only [same, co, cs, k, eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, h, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, Option.map_some]
  exact Den_eq_v hd.toDedupDefs _ _

theorem Den_if {p f g x : V} {b : Bool} (h : Den defs reg p x = some (Mu.tv b)) :
    Den defs reg (if_ p f g) x = if b then Den defs reg f x else Den defs reg g x := by
  rw [if_, eIf hd.base, h, Option.bind_some, isT_tv]

theorem Den_k (c x : V) : Den defs reg (k c) x = some c := eK hd.base c x

theorem Den_then (fs : List V) (f x : V) : Den defs reg (co (fs ++ [f])) x = (Den defs reg f x).bind (Den defs reg (co fs)) := by
  rw [co, eC hd.base, compL_append]
  have : compL (Den defs reg) fs = Den defs reg (co fs) := funext fun y => (eC hd.base fs y).symm
  rw [this]
  rfl

theorem Den_one (f x : V) : Den defs reg (co [f]) x = Den defs reg f x := by simp [co, eC hd.base, compL]

/-- Whether a value is one of some constants. -/
theorem Den_among {f x : V} {v : Obj} (h : Den defs reg f x = some v.toV) (l : List Obj) :
    Den defs reg (co [.s "theta:member", cs [f, k (Obj.q l).toV]]) x = some (Mu.tv (l.any (Obj.beq v))) := by
  have hm := Den_member hd.toBaseDefs (reg := reg) v l
  simp only [co, cs, k, eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, h, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, Option.map_some]
  rw [toV_tv] at hm
  exact hm

theorem Den_width (x : V) : Den defs reg (.s "http:width") x = some (Mu.tv (wide x)) := by
  rw [Den_http hd (f := widthF) (by simp only [written]; exact List.mem_cons_of_mem _ List.mem_cons_self)]
  simp only [widthF]
  rw [Den_if hd (Den_atom hd.toDedupDefs x)]
  cases h : isAtomV x
  · simp only [Bool.false_eq_true, ite_false, Den_k hd, wide, h, Bool.false_and]; rfl
  · simp only [ite_true]
    generalize ht : shown x = t
    have hc : Den defs reg (.s "chars") (.s t) = some (.q (t.toList.map fun c => V.s (String.singleton c)).toArray) := by
      refine (Den_chars_obj hd.toBaseDefs (reg := reg) t).trans ?_
      rw [toV_q, List.map_map]; rfl
    have size : Den defs reg (co [.s "length", .s "chars"]) (.s t) = some (.n t.toList.length) := by
      simp only [co, eC hd.base, compL, hc, Option.bind_eq_bind, Option.bind_some, Den_length_v hd.toDedupDefs, List.length_map]
    rw [show co [if_ (co [.s "theta:subset", cs [.s "chars", k (letters digits).toV]]) _ (k (.s "F")), spelt] =
      co ([_] ++ [spelt]) from rfl, Den_then hd, Den_spelt hd x h, ht, Option.bind_some]
    rw [Den_one hd, Den_if hd (Den_letters hd t _)]
    unfold wide
    simp only [ht, h, Bool.true_and]
    cases hdig : t.toList.all fun c => digits.contains c
    · simp only [Bool.false_eq_true, ite_false, Den_k hd, Bool.false_and]; rfl
    · simp only [ite_true, Bool.true_and]
      rw [Den_if hd (Den_same hd size _)]
      cases hl : t.toList with
      | nil => simp [veq, Den_k hd]; rfl
      | cons c r =>
        have first : Den defs reg (co [.n 1, .s "chars"]) (.s t) = some (.s (String.singleton c)) := by
          simp only [co, eC hd.base, compL, hc, hl, Option.bind_eq_bind, Option.bind_some, List.map_cons]
          exact eN1 _ _
        have whole : Den defs reg (co [.s "length", .s "chars"]) (.s t) = some (Obj.n (r.length + 1)).toV := by
          rw [size, hl]; rfl
        have none_ : veq (.n ((c :: r).length : Int)) (.n 0) = false := by
          simp only [veq, List.length_cons, beq_eq_false_iff_ne]; omega
        have zero : veq (.s (String.singleton c)) (.s "0") = (c == '0') := by
          show (String.singleton c == "0") = _
          rw [Bool.eq_iff_iff]
          simp only [beq_iff_eq]
          exact ⟨fun h => by simpa using congrArg String.toList h, fun h => by rw [h]; rfl⟩
        rw [none_]
        simp only [Bool.false_eq_true, ite_false]
        rw [Den_if hd (Den_same hd first _), zero]
        have four : ([Obj.n 1, .n 2, .n 3, .n 4].any (Obj.beq (.n (r.length + 1)))) = decide (r.length + 1 < 5) := by
          have same : ∀ a b : Nat, Obj.beq (.n a) (.n b) = (a == b) := fun _ _ => rfl
          simp only [List.any_cons, List.any_nil, same, Bool.or_false]
          rw [Bool.eq_iff_iff]
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
          omega
        rw [Den_if hd (Den_among hd whole [.n 1, .n 2, .n 3, .n 4]), four, Den_if hd (Den_same hd size _), hl]
        have five : veq (.n ((c :: r).length : Int)) (.n 5) = (r.length + 1 == 5) := by
          rw [Bool.eq_iff_iff]
          simp only [veq, List.length_cons, beq_iff_eq]
          omega
        have least : Den defs reg (co [.s "le", cs [.s "id", k (.s "65535")]]) (.s t) =
            some (Mu.tv (compare t "65535" != .gt)) := by
          simp only [co, cs, k, eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, eId hd.base,
            Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
          rw [eP hd.le (by decide)]
          simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.cmpAtoms]
        rw [five, least]
        have begins : ((c :: r).head? != some '0') = !(c == '0') := rfl
        rw [begins, show (c :: r != []) = true from rfl]
        simp only [Den_k hd, List.length_cons]
        generalize (c == '0') = a
        generalize decide (r.length + 1 < 5) = b
        generalize (r.length + 1 == 5) = d
        generalize (compare t "65535" != .gt) = e
        cases a <;> cases b <;> cases d <;> rfl

theorem named_word : word.Named defs reg := Den_word hd
theorem named_width : width.Named defs reg := Den_width hd

end answers

theorem total_word : word.Total := total_atom _ _
theorem total_width : width.Total := total_atom _ _
theorem total_filled : filled.Total := total_both total_text (total_non (total_is _))
theorem total_flag : flag.Total := total_either (total_is _) (total_is _)
theorem total_list {s : Shape} (h : s.Total) : (list s).Total := total_both (total_each h) (total_non (total_is _))
theorem total_pairs {s : Shape} (h : s.Total) : (pairs s).Total :=
  total_each (total_tuple (by simp [total_word, h]))

/-- Whatever a body is, each of the tests answers of it. -/
theorem total_submission : submission.Total :=
  total_either (total_tuple (by simp [total_list total_word, total_word, total_pairs total_text]))
    (total_tuple (by simp [total_word, total_pairs total_word]))

theorem total_entry : entry.Total := total_tuple (by simp [total_word, total_each total_word, total_flag])
theorem total_pane : pane.Total :=
  total_either (total_tuple (by simp [total_is, total_text]))
    (total_tuple (by simp [total_is, total_either (total_is _) (total_is _)]))

theorem total_frame : frame.Total := by
  have w : (tuple [filled, width]).Total := total_tuple (by simp [total_filled, total_width])
  have from_ : (Shape.either .text (.is phi)).Total := total_either total_text (total_is _)
  have home : (Shape.either (tuple [.is phi]) (.each filled)).Total :=
    total_either (total_tuple (by simp [total_is])) (total_each total_filled)
  have wides : (Shape.either (tuple [tuple [filled, width]]) (tuple [tuple [filled, width], tuple [filled, width]])).Total :=
    total_either (total_tuple (by simp [w])) (total_tuple (by simp [w]))
  exact total_either (total_tuple (by simp [total_each total_any, home, wides, total_each total_text, from_]))
    (total_tuple (by simp [total_each total_any, home, wides, total_each total_text, from_]))

theorem total_first {s : Shape} (h : s.Total) : (Shape.both (list .any) (.nth 1 s)).Total := fun x => by
  simp only [Shape.fits, (total_list total_any).fits x, Option.bind_some]
  cases e : (list .any).says x with
  | false => rfl
  | true =>
    match x, e with
    | .q ⟨y :: ys⟩, _ =>
      have pick : (select (m := Except String) ((1 : Nat) : Int) (.q (y :: ys).toArray)).toOption = some y := select_at [] y ys
      simp only [ite_true]
      rw [pick]
      exact h y

theorem total_linked : linked.Total := fun x => by
  have inner := total_first (total_tuple (ss := [.is (.s "submit"), .any, .any, .any]) (by simp [total_is, total_any]))
  have sizes : (Shape.either (.long 6) (.long 7)).Total := total_either (total_long _) (total_long _)
  simp only [linked, both_fits, sizes.fits x, Option.bind_some]
  cases e : (Shape.either (.long 6) (.long 7)).says x with
  | false => rfl
  | true =>
    match x, e with
    | .q ⟨y :: z :: ys⟩, _ =>
      have pick : (select (m := Except String) ((2 : Nat) : Int) (.q (y :: z :: ys).toArray)).toOption = some z :=
        select_at [y] z ys
      simp only [ite_true, nth_fits]
      rw [pick]
      exact inner z

/-- Where each slot is a pane with its entries, whether each pane is there once has an answer. -/
theorem apart_fits {v : V} (h : (Shape.each (tuple [pane, .each entry])).says v = true) : (Shape.apart.fits v).isSome = true := by
  have slot : (tuple [pane, .each entry]).Total := total_tuple (by simp [total_pane, total_each total_entry])
  cases v with
  | q ws =>
    obtain ⟨ws⟩ := ws
    simp only [Shape.says, Shape.fits, each_fits slot, Option.map_some, Option.getD_some, List.all_map, List.all_eq_true] at h
    have : ∃ ks, ws.mapM (fun x => (select (m := Except String) 1 x).toOption) = some ks := by
      induction ws with
      | nil => exact ⟨[], rfl⟩
      | cons w ws ih =>
        obtain ⟨ks, hk⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
        have hw := h w List.mem_cons_self
        simp only [Function.comp, id, Shape.says, tuple_fits [pane, .each entry] (by simp [total_pane, total_each total_entry]),
          Option.getD_some] at hw
        match w, hw with
        | .q ⟨a :: as⟩, _ =>
          have pick : (select (m := Except String) ((1 : Nat) : Int) (.q (a :: as).toArray)).toOption = some a := select_at [] a as
          exact ⟨a :: ks, by rw [List.mapM_cons, show (1 : Int) = ((1 : Nat) : Int) from rfl, pick]; simp [hk]⟩
    obtain ⟨ks, hk⟩ := this
    simp [Shape.fits, hk]
  | _ => rfl

theorem total_panes : panes.Total := by
  have slots : (Shape.each (tuple [pane, .each entry])).Total :=
    total_each (total_tuple (by simp [total_pane, total_each total_entry]))
  have vetoes : (Shape.each (tuple [pane, entry])).Total := total_each (total_tuple (by simp [total_pane, total_entry]))
  have of : ∀ (op e : Shape), op.Total → e.Total → ∀ x, ∃ b, (tuple [.text, .each (tuple [pane, .each entry]), op, .text, .text, e,
      flag, .each (tuple [pane, entry])]).fits x = some b ∧ (b = true → ((Shape.nth 2 .apart).fits x).isSome = true) := fun op e ho he x => by
    have all : ∀ s ∈ [.text, .each (tuple [pane, .each entry]), op, .text, .text, e, flag, .each (tuple [pane, entry])], s.Total := by
      simp [total_text, slots, ho, he, total_flag, vetoes]
    refine ⟨_, tuple_fits _ all x, fun h => ?_⟩
    match x, h with
    | .q ⟨[a]⟩, h => exact absurd h (by simp [eachOf])
    | .q ⟨a :: v :: r⟩, h =>
      have held : (Shape.each (tuple [pane, .each entry])).says v = true := by
        simp only [eachOf, Bool.and_eq_true] at h
        exact h.2.1
      have pick : (select (m := Except String) ((2 : Nat) : Int) (.q (a :: v :: r).toArray)).toOption = some v := select_at [a] v r
      simp only [nth_fits]
      rw [pick]
      exact apart_fits held
  intro x
  obtain ⟨b, hb, sb⟩ := of word entry total_word total_entry x
  obtain ⟨c, hc, sc⟩ := of (.both word (.non (.is (.s "show")))) (.is phi) (total_both total_word (total_non (total_is _))) (total_is _) x
  simp only [panes, both_fits, either_fits, hb, hc, Option.bind_some]
  cases b
  · cases c
    · simp
    · simpa using sc rfl
  · simpa using sb rfl

/-! ### What a request asks -/

def refused (status : String) : V := .q #[.s status]

/-- What a submission asks: it comes as JSON, and has the shape of one. -/
def submits (json : Bool) (args frame : V) : V :=
  if json then if submission.says args then .q #[.s "submit", args, frame, .s "405"] else refused "400" else refused "415"

/-- What a body of a shape asks of a verb. -/
def reading (verb : String) (shape : Shape) (body : V) : V :=
  if shape.says body then .q #[.s verb, body, phi, .s "404"] else refused "400"

section asked
variable {defs : Defs} {reg : Reg} (hd : HttpDefs defs)
include hd

/-- A definition that is a shape's test says what the shape says. -/
theorem Den_shaped {n : String} {s : Shape} (h : (n, s.form) ∈ written) (hn : s.Named defs reg) (ht : s.Total) (x : V) :
    Den defs reg (.s n) x = some (Mu.tv (s.says x)) := by
  rw [Den_http hd h, s.form_fits hd.toThetaDefs hn, ht.fits x]; rfl

theorem Den_submission (x : V) : Den defs reg (.s "http:submission") x = some (Mu.tv (submission.says x)) :=
  Den_shaped hd (List.mem_of_getElem? (i := 5) rfl) (by
    simp only [submission, tuple, members, list, pairs, Shape.Named, named_word hd, and_self, List.length_cons]) total_submission x

theorem Den_frame (x : V) : Den defs reg (.s "http:frame") x = some (Mu.tv (frame.says x)) :=
  Den_shaped hd (List.mem_of_getElem? (i := 6) rfl) (by
    simp only [frame, tuple, members, filled, Shape.Named, named_width hd, and_self, List.cons_append, List.nil_append]) total_frame x

theorem Den_panes (x : V) : Den defs reg (.s "http:panes") x = some (Mu.tv (panes.says x)) :=
  Den_shaped hd (List.mem_of_getElem? (i := 7) rfl) (by
    simp only [panes, pane, entry, flag, tuple, members, Shape.Named, named_word hd, and_self]) total_panes x

theorem Den_linked (x : V) : Den defs reg (.s "http:linked") x = some (Mu.tv (linked.says x)) :=
  Den_shaped hd (List.mem_of_getElem? (i := 8) rfl) (by
    simp only [linked, list, tuple, members, Shape.Named, and_self]) total_linked x

theorem Den_submits (js : Bool) (ty args frame : V) (hj : Den defs reg (.s "http:json") ty = some (Mu.tv js)) :
    Den defs reg (.s "http:submits") (.q #[ty, args, frame]) = some (submits js args frame) := by
  rw [Den_http hd (List.mem_of_getElem? (i := 10) rfl)]
  have h1 : Den defs reg (co [.s "http:json", .n 1]) (.q #[ty, args, frame]) = some (Mu.tv js) := by
    rw [show co [.s "http:json", .n 1] = co ([.s "http:json"] ++ [.n 1]) from rfl, Den_then hd,
      show Den defs reg (.n 1) (.q #[ty, args, frame]) = some ty from eN1 _ _, Option.bind_some, Den_one hd, hj]
  have h2 : Den defs reg (co [.s "http:submission", .n 2]) (.q #[ty, args, frame]) = some (Mu.tv (submission.says args)) := by
    rw [show co [.s "http:submission", .n 2] = co ([.s "http:submission"] ++ [.n 2]) from rfl, Den_then hd,
      show Den defs reg (.n 2) (.q #[ty, args, frame]) = some args from eN2 _ _ _, Option.bind_some, Den_one hd, Den_submission hd]
  rw [submitsF, Den_if hd h1, Den_if hd h2]
  unfold submits
  cases js
  · exact Den_k hd _ _
  · cases submission.says args
    · exact Den_k hd _ _
    · simp only [ite_true, cs, eS hd.base, List.mapM_cons, List.mapM_nil, Den_k hd,
        show Den defs reg (.n 2) (.q #[ty, args, frame]) = some args from eN2 _ _ _,
        show Den defs reg (.n 3) (.q #[ty, args, frame]) = some frame from eN3 _ _ _ _, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, Option.map_some]

/-- A GET asks the resource at its path. -/
theorem asked_read (path ty body : V) :
    Den defs reg (.s "http:asked") (.q #[.s "GET", path, ty, body]) = some (.q #[.s "resource", .q #[path], phi, .s "404"]) := by
  rw [Den_http hd (List.mem_of_getElem? (i := 12) rfl), askedF, Den_if hd (Den_same hd (eN1 _ _) _)]
  simp only [show veq (.s "GET") (.s "GET") = true from rfl, ite_true, cs, eS hd.base, List.mapM_cons, List.mapM_nil, Den_k hd,
    show Den defs reg (.n 2) (.q #[.s "GET", path, ty, body]) = some path from eN2 _ _ _, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, Option.map_some]

theorem Den_reads (verb name : String) (s : Shape) (hs : ∀ x, Den defs reg (.s name) x = some (Mu.tv (s.says x)))
    (m p ty body : V) : Den defs reg (reads verb name) (.q #[m, p, ty, body]) = some (reading verb s body) := by
  have fourth : Den defs reg (.n 4) (.q #[m, p, ty, body]) = some body := eN4 _ _ _ _ _
  have h : Den defs reg (co [.s name, .n 4]) (.q #[m, p, ty, body]) = some (Mu.tv (s.says body)) := by
    rw [show co [.s name, .n 4] = co ([.s name] ++ [.n 4]) from rfl, Den_then hd, fourth, Option.bind_some, Den_one hd, hs]
  rw [reads, Den_if hd h, reading]
  cases s.says body
  · exact Den_k hd _ _
  · simp only [ite_true, cs, eS hd.base, List.mapM_cons, List.mapM_nil, Den_k hd, fourth, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, Option.map_some]

/-- What a POST asks, by the name that it is sent to. -/
theorem asked_post (name : String) (ty body : V) (js : Bool) (hj : Den defs reg (.s "http:json") ty = some (Mu.tv js)) :
    Den defs reg (.s "http:asked") (.q #[.s "POST", .q #[.s name], ty, body]) =
      if name = "submit" then some (submits js body phi)
      else if name = "navigate" then
        if linked.says body then Den defs reg (.s "http:follows") (.q #[.s "POST", .q #[.s name], ty, body])
        else some (reading "navigate" frame body)
      else if name = "panes" then some (reading "panes" panes body)
      else some (refused "405") := by
  have path : ∀ o : String, veq (.q #[.s name]) (.q #[.s o]) = decide (name = o) := fun o => by
    rw [Bool.eq_iff_iff]; simp [veq, veqL]
  have e2 : Den defs reg (.n 2) (.q #[.s "POST", .q #[.s name], ty, body]) = some (.q #[.s name]) := eN2 _ _ _
  have e3 : Den defs reg (.n 3) (.q #[.s "POST", .q #[.s name], ty, body]) = some ty := eN3 _ _ _ _
  have e4 : Den defs reg (.n 4) (.q #[.s "POST", .q #[.s name], ty, body]) = some body := eN4 _ _ _ _ _
  rw [Den_http hd (List.mem_of_getElem? (i := 12) rfl), askedF, Den_if hd (Den_same hd (eN1 _ _) _),
    show veq (.s "POST") (.s "GET") = false from rfl, ite_eq_right (by decide), Den_if hd (Den_same hd (eN1 _ _) _),
    show veq (.s "POST") (.s "POST") = true from rfl, ite_eq_left rfl, Den_if hd (Den_same hd e2 _), path]
  by_cases h1 : name = "submit"
  · simp only [h1, decide_true, ite_true]
    subst h1
    rw [show co [.s "http:submits", cs [.n 3, .n 4, k phi]] = co ([.s "http:submits"] ++ [cs [.n 3, .n 4, k phi]]) from rfl,
      Den_then hd]
    simp only [cs, eS hd.base, List.mapM_cons, List.mapM_nil, Den_k hd, e3, e4, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, Option.map_some, Den_one hd]
    exact Den_submits hd js ty body phi hj
  simp only [h1, decide_false, Bool.false_eq_true, ite_false]
  rw [Den_if hd (Den_same hd e2 _), path]
  by_cases h2 : name = "navigate"
  · have hl : Den defs reg (co [.s "http:linked", .n 4]) (.q #[.s "POST", .q #[.s name], ty, body]) =
        some (Mu.tv (linked.says body)) := by
      rw [show co [.s "http:linked", .n 4] = co ([.s "http:linked"] ++ [.n 4]) from rfl, Den_then hd, e4, Option.bind_some,
        Den_one hd, Den_linked hd]
    rw [decide_eq_true h2, ite_eq_left rfl, ite_eq_left h2, Den_if hd hl,
      Den_reads hd "navigate" "http:frame" frame (Den_frame hd)]
  simp only [h2, decide_false, Bool.false_eq_true, ite_false]
  rw [Den_if hd (Den_same hd e2 _), path]
  by_cases h3 : name = "panes"
  · simp only [h3, decide_true, ite_true]
    exact Den_reads hd "panes" "http:panes" panes (Den_panes hd) _ _ _ _
  · simp only [h3, decide_false, Bool.false_eq_true, ite_false]
    exact Den_k hd _ _

/-- The address that a link submits to: the path of an entity, or a collection and an id in it. -/
def toward (to id : V) : V := if isAtomV to then .q #[to, id] else to

/-- A frame that follows a link which submits asks what the link and the fields beside it say, and the answer is drawn in
the same frame at the address that the link submits to. -/
theorem asked_link (path ty s to id op : V) (fields rest : List V) (js : Bool)
    (hj : Den defs reg (.s "http:json") ty = some (Mu.tv js)) :
    Den defs reg (.s "http:follows") (.q #[.s "POST", path, ty,
        .q (s :: .q (.q #[.s "submit", to, id, op] :: fields).toArray :: rest).toArray]) =
      some (if frame.says (.q (s :: toward to id :: rest).toArray) then
        submits js (.q #[to, id, op, .q fields.toArray]) (.q #[.q (s :: toward to id :: rest).toArray]) else refused "400") := by
  generalize hx : V.q (s :: .q (.q #[.s "submit", to, id, op] :: fields).toArray :: rest).toArray = x
  have e3 : Den defs reg (.n 3) (.q #[.s "POST", path, ty, x]) = some ty := eN3 _ _ _ _
  have e4 : Den defs reg (.n 4) (.q #[.s "POST", path, ty, x]) = some x := eN4 _ _ _ _ _
  have s1 : Den defs reg (.n 1) x = some s := by rw [← hx]; exact eN1 _ _
  have s2 : Den defs reg (.n 2) x = some (.q (.q #[.s "submit", to, id, op] :: fields).toArray) := by rw [← hx]; exact eN2 _ _ _
  have l1 : Den defs reg (.n 1) (.q (.q #[.s "submit", to, id, op] :: fields).toArray) = some (.q #[.s "submit", to, id, op]) := eN1 _ _
  have k2 : Den defs reg (.n 2) (.q #[.s "submit", to, id, op]) = some to := eN2 _ _ _
  have k3 : Den defs reg (.n 3) (.q #[.s "submit", to, id, op]) = some id := eN3 _ _ _ _
  have k4 : Den defs reg (.n 4) (.q #[.s "submit", to, id, op]) = some op := eN4 _ _ _ _ _
  have tail : ∀ (a : V) (l : List V), Den defs reg (.s "tl") (.q (a :: l).toArray) = some (.q l.toArray) := fun a l => by
    rw [eP hd.base.tl (by decide)]; simp [primOr, Mu.prim, Mu.seq]
  have moved : Den defs reg (.s "http:moved") x = some (.q (s :: toward to id :: rest).toArray) := by
    have link : Den defs reg (co [.n 2, .n 1, .n 2]) x = some to := by
      simp only [co, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, s2, l1, k2]
    have other : Den defs reg (co [.n 3, .n 1, .n 2]) x = some id := by
      simp only [co, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, s2, l1, k3]
    have atom : Den defs reg (co [.s "atom", co [.n 2, .n 1, .n 2]]) x = some (Mu.tv (isAtomV to)) := by
      rw [show co [.s "atom", co [.n 2, .n 1, .n 2]] = co ([.s "atom"] ++ [co [.n 2, .n 1, .n 2]]) from rfl, Den_then hd, link,
        Option.bind_some, Den_one hd, Den_atom hd.toDedupDefs]
    have goal : Den defs reg (if_ (co [.s "atom", co [.n 2, .n 1, .n 2]]) (cs [co [.n 2, .n 1, .n 2], co [.n 3, .n 1, .n 2]])
        (co [.n 2, .n 1, .n 2])) x = some (toward to id) := by
      rw [Den_if hd atom, toward]
      cases isAtomV to
      · exact link
      · simp only [ite_true, cs, eS hd.base, List.mapM_cons, List.mapM_nil, link, other, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some, Option.map_some]
    have after : Den defs reg (co [.s "tl", .s "tl"]) x = some (.q rest.toArray) := by
      rw [← hx]; simp only [co, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, tail]
    have outer : ∀ (f g : V) (v : V) (l : List V), Den defs reg f x = some v → Den defs reg g x = some (.q l.toArray) →
        Den defs reg (co [.s "apndl", cs [f, g]]) x = some (.q (v :: l).toArray) := fun f g v l hf hg => by
      simp only [co, cs, eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, hf, hg, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, Option.map_some]
      exact Den_apndl_v hd.toDedupDefs _ _
    rw [Den_http hd (List.mem_of_getElem? (i := 9) rfl)]
    exact outer _ _ _ _ s1 (outer _ _ _ _ goal after)
  have whole : Den defs reg (co [.s "http:moved", .n 4]) (.q #[.s "POST", path, ty, x]) =
      some (.q (s :: toward to id :: rest).toArray) := by
    rw [show co [.s "http:moved", .n 4] = co ([.s "http:moved"] ++ [.n 4]) from rfl, Den_then hd, e4, Option.bind_some,
      Den_one hd, moved]
  have test : Den defs reg (co [.s "http:frame", co [.s "http:moved", .n 4]]) (.q #[.s "POST", path, ty, x]) =
      some (Mu.tv (frame.says (.q (s :: toward to id :: rest).toArray))) := by
    rw [show co [.s "http:frame", co [.s "http:moved", .n 4]] = co ([.s "http:frame"] ++ [co [.s "http:moved", .n 4]]) from rfl,
      Den_then hd, whole, Option.bind_some, Den_one hd, Den_frame hd]
  rw [Den_http hd (List.mem_of_getElem? (i := 11) rfl), followsF, Den_if hd test]
  cases frame.says (.q (s :: toward to id :: rest).toArray)
  · exact Den_k hd _ _
  · simp only [ite_true]
    rw [show ∀ g, co [.s "http:submits", g] = co ([.s "http:submits"] ++ [g]) from fun _ => rfl, Den_then hd]
    have a2 : Den defs reg (co [.n 2, .n 1, .n 2, .n 4]) (.q #[.s "POST", path, ty, x]) = some to := by
      simp only [co, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, e4, s2, l1, k2]
    have a3 : Den defs reg (co [.n 3, .n 1, .n 2, .n 4]) (.q #[.s "POST", path, ty, x]) = some id := by
      simp only [co, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, e4, s2, l1, k3]
    have a4 : Den defs reg (co [.n 4, .n 1, .n 2, .n 4]) (.q #[.s "POST", path, ty, x]) = some op := by
      simp only [co, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, e4, s2, l1, k4]
    have a5 : Den defs reg (co [.s "tl", .n 2, .n 4]) (.q #[.s "POST", path, ty, x]) = some (.q fields.toArray) := by
      simp only [co, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, e4, s2, tail]
    simp only [cs, eS hd.base, List.mapM_cons, List.mapM_nil, e3, a2, a3, a4, a5, whole, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, Option.map_some, Den_one hd]
    exact Den_submits hd js ty _ _ hj

/-- No other method asks anything. -/
theorem asked_else (m : String) (path ty body : V) (hg : m ≠ "GET") (hp : m ≠ "POST") :
    Den defs reg (.s "http:asked") (.q #[.s m, path, ty, body]) = some (refused "405") := by
  have method : ∀ o : String, veq (.s m) (.s o) = decide (m = o) := fun o => by rw [Bool.eq_iff_iff]; simp [veq]
  rw [Den_http hd (List.mem_of_getElem? (i := 12) rfl), askedF, Den_if hd (Den_same hd (eN1 _ _) _), method,
    decide_eq_false hg, ite_eq_right (by decide), Den_if hd (Den_same hd (eN1 _ _) _), method, decide_eq_false hp,
    ite_eq_right (by decide)]
  exact Den_k hd _ _

/-! ### What is answered -/

/-- The statuses that a browser sees as a page. -/
def seen (status : String) : Bool := ["200", "401", "403", "404"].contains status

omit hd in
theorem any_atoms (v : String) (l : List String) : ((l.map Obj.a).any (Obj.beq (.a v))) = l.contains v := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.any_cons, ih, List.contains_cons]; rfl

theorem Den_paged (accept : V) (status : String) (w : Bool) (hw : Den defs reg (.s "http:wants") accept = some (Mu.tv w)) :
    Den defs reg (.s "http:paged") (.q #[accept, .s status]) = some (Mu.tv (seen status && w)) := by
  have e1 : Den defs reg (.n 1) (.q #[accept, .s status]) = some accept := eN1 _ _
  have e2 : Den defs reg (.n 2) (.q #[accept, .s status]) = some (Obj.a status).toV := eN2 _ _ _
  rw [Den_http hd (List.mem_of_getElem? (i := 4) rfl), pagedF, Den_if hd (Den_among hd e2 (["200", "401", "403", "404"].map .a)),
    any_atoms]
  unfold seen
  cases ["200", "401", "403", "404"].contains status
  · exact Den_k hd _ _
  · simp only [ite_true, Bool.true_and]
    rw [show co [.s "http:wants", .n 1] = co ([.s "http:wants"] ++ [.n 1]) from rfl, Den_then hd, e1, Option.bind_some, Den_one hd, hw]

/-- An answer's rows, each a name and its value. -/
def told (rows : List (String × V)) : V := .q (rows.map fun r => V.q #[.s r.1, r.2]).toArray

/-- The value of the first row that has a name. -/
def saying (rows : List (String × V)) (name : String) : V := ((rows.find? (·.1 = name)).map (·.2)).getD phi

omit hd in
theorem saying_first (rows : List (String × V)) (name : String) :
    saying rows name = ((rows.map fun r => if r.1 = name then [r.2] else []).flatten.head?).getD phi := by
  unfold saying
  induction rows with
  | nil => rfl
  | cons r rows ih => by_cases h : r.1 = name <;> simp [h, ih]

/-- A member of a JSON object is the value of the first row that has its name. -/
theorem Den_json_get (tag : V) (rows : List (String × V)) (name : String) :
    Den defs reg (.s "json:get") (.q #[.q #[tag, told rows], .s name]) = some (saying rows name) := by
  have pair : Den defs reg (cs [co [.n 2, .n 1], .n 2]) (.q #[.q #[tag, told rows], .s name]) = some (.q #[told rows, .s name]) := by
    have a : Den defs reg (co [.n 2, .n 1]) (.q #[.q #[tag, told rows], .s name]) = some (told rows) := by
      rw [show co [.n 2, .n 1] = co ([.n 2] ++ [.n 1]) from rfl, Den_then hd,
        show Den defs reg (.n 1) (.q #[.q #[tag, told rows], .s name]) = some (.q #[tag, told rows]) from eN1 _ _,
        Option.bind_some, Den_one hd]
      exact eN2 _ _ _
    rw [cs, eS hd.base]
    simp only [List.mapM_cons, List.mapM_nil, a, show Den defs reg (.n 2) (.q #[.q #[tag, told rows], .s name]) = some (.s name) from
      eN2 _ _ _, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  have each : ∀ r ∈ rows, Den defs reg (if_ (co [.s "eq", cs [co [.n 1, .n 1], .n 2]]) (cs [co [.n 2, .n 1]]) (k phi))
      (V.q #[.q #[.s r.1, r.2], .s name]) = some (.q (if r.1 = name then [r.2] else []).toArray) := by
    intro r _
    have first : Den defs reg (.n 1) (V.q #[.q #[.s r.1, r.2], .s name]) = some (.q #[.s r.1, r.2]) := eN1 _ _
    have key : Den defs reg (co [.n 1, .n 1]) (V.q #[.q #[.s r.1, r.2], .s name]) = some (.s r.1) := by
      rw [show co [.n 1, .n 1] = co ([.n 1] ++ [.n 1]) from rfl, Den_then hd, first, Option.bind_some, Den_one hd]; exact eN1 _ _
    have val : Den defs reg (co [.n 2, .n 1]) (V.q #[.q #[.s r.1, r.2], .s name]) = some r.2 := by
      rw [show co [.n 2, .n 1] = co ([.n 2] ++ [.n 1]) from rfl, Den_then hd, first, Option.bind_some, Den_one hd]; exact eN2 _ _ _
    have both : Den defs reg (cs [co [.n 1, .n 1], .n 2]) (V.q #[.q #[.s r.1, r.2], .s name]) = some (.q #[.s r.1, .s name]) := by
      rw [cs, eS hd.base]
      simp only [List.mapM_cons, List.mapM_nil, key, show Den defs reg (.n 2) (V.q #[.q #[.s r.1, r.2], .s name]) = some (.s name) from
        eN2 _ _ _, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
    have test : Den defs reg (co [.s "eq", cs [co [.n 1, .n 1], .n 2]]) (V.q #[.q #[.s r.1, r.2], .s name]) =
        some (Mu.tv (decide (r.1 = name))) := by
      rw [show co [.s "eq", cs [co [.n 1, .n 1], .n 2]] = co ([.s "eq"] ++ [cs [co [.n 1, .n 1], .n 2]]) from rfl, Den_then hd, both,
        Option.bind_some, Den_one hd, Den_eq_v hd.toDedupDefs]
      congr 2
    rw [Den_if hd test]
    by_cases h : r.1 = name
    · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h, cs, eS hd.base]
      simp only [List.mapM_cons, List.mapM_nil, val, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      exact Den_k hd _ _
  rw [Den_http hd (List.mem_of_getElem? (i := 16) rfl), getF,
    show ∀ a b c d e : V, co [a, b, c, d, e] = co ([a, b, c, d] ++ [e]) from fun _ _ _ _ _ => rfl, Den_then hd, pair, Option.bind_some,
    show ∀ a b c d : V, co [a, b, c, d] = co ([a, b, c] ++ [d]) from fun _ _ _ _ => rfl, Den_then hd, told,
    Den_distr_v hd.toDedupDefs, Option.bind_some, List.map_map,
    show ((fun y => V.q #[y, V.s name]) ∘ fun r : String × V => V.q #[V.s r.1, r.2]) = fun r => V.q #[.q #[.s r.1, r.2], .s name] from rfl,
    show ∀ a b c : V, co [a, b, c] = co ([a, b] ++ [c]) from fun _ _ _ => rfl, Den_then hd,
    Den_alpha hd.toThetaDefs _ _ (fun r => V.q (if r.1 = name then [r.2] else []).toArray) rows each, Option.bind_some,
    show ∀ a b : V, co [a, b] = co ([a] ++ [b]) from fun _ _ => rfl, Den_then hd]
  have flat := Den_flatten hd.toBaseDefs (reg := reg) (rows.map fun r => if r.1 = name then [r.2] else [])
  rw [List.map_map] at flat
  rw [show (rows.map fun r => V.q (if r.1 = name then [r.2] else []).toArray) =
    rows.map ((fun l => V.q l.toArray) ∘ fun r => if r.1 = name then [r.2] else []) from rfl, flat, Option.bind_some, Den_one hd]
  rw [saying_first]
  cases (rows.map fun r => if r.1 = name then [r.2] else []).flatten with
  | nil => rw [Den_if hd (b := true) (by rw [Den_null_v hd.toDedupDefs]; rfl), ite_eq_left rfl]; exact eId hd.base _
  | cons v l => rw [Den_if hd (b := false) (by rw [Den_null_v hd.toDedupDefs]; rfl), ite_eq_right (by decide)]; exact eN1 _ _

theorem Den_said (rows : List (String × V)) (name : String) :
    Den defs reg (.s "http:said") (.q #[told rows, .s name]) = some (saying rows name) := by
  rw [Den_http hd (List.mem_of_getElem? (i := 15) rfl), saidF,
    show ∀ a b : V, co [a, b] = co ([a] ++ [b]) from fun _ _ => rfl, Den_then hd]
  have : Den defs reg (cs [cs [k phi, .n 1], .n 2]) (.q #[told rows, .s name]) = some (.q #[.q #[phi, told rows], .s name]) := by
    simp only [cs, eS hd.base, List.mapM_cons, List.mapM_nil, Den_k hd, show Den defs reg (.n 1) (.q #[told rows, .s name]) =
      some (told rows) from eN1 _ _, show Den defs reg (.n 2) (.q #[told rows, .s name]) = some (.s name) from eN2 _ _ _,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  rw [this, Option.bind_some, Den_one hd, Den_json_get hd]

section answer
variable (db caller accept args frame absent : V) (rows : List (String × V))

/-- The operand of the answer to a verb. -/
def heard (out : V) (verb : String) : V := .q #[db, caller, accept, .q #[.s verb, args, frame, absent], out]

theorem heard_said (name verb : String) :
    Den defs reg (co [.s "http:said", cs [.n 5, k (.s name)]]) (heard db caller accept args frame absent (told rows) verb) =
      some (saying rows name) := by
  have e5 : Den defs reg (.n 5) (heard db caller accept args frame absent (told rows) verb) = some (told rows) := eN5 _ _ _ _ _ _
  rw [show co [.s "http:said", cs [.n 5, k (.s name)]] = co ([.s "http:said"] ++ [cs [.n 5, k (.s name)]]) from rfl, Den_then hd]
  simp only [cs, eS hd.base, List.mapM_cons, List.mapM_nil, Den_k hd, e5, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    Option.map_some, Den_one hd]
  exact Den_said hd rows name

theorem heard_verb (out : V) (verb name : String) :
    Den defs reg (same (co [.n 1, .n 4]) (.s name)) (heard db caller accept args frame absent out verb) =
      some (Mu.tv (decide (verb = name))) := by
  have h : Den defs reg (co [.n 1, .n 4]) (heard db caller accept args frame absent out verb) = some (.s verb) := by
    rw [show co [.n 1, .n 4] = co ([.n 1] ++ [.n 4]) from rfl, Den_then hd,
      show Den defs reg (.n 4) (heard db caller accept args frame absent out verb) = some (.q #[.s verb, args, frame, absent]) from
        eN4 _ _ _ _ _, Option.bind_some, Den_one hd]
    exact eN1 _ _
  rw [Den_same hd h]
  congr 2

/-- A resource is answered by the browser's page where a page is accepted and the status is one that is seen, and
otherwise by the resource itself, each under the resource's status. -/
theorem answered_read (status : String) (w : Bool) (hw : Den defs reg (.s "http:wants") accept = some (Mu.tv w))
    (hs : saying rows "status" = .s status) :
    Den defs reg (.s "http:answered") (heard db caller accept args frame absent (told rows) "resource") =
      some (if seen status && w then .q #[.s status, .s "page", phi] else .q #[.s status, .s "object", told rows]) := by
  have st := heard_said hd (reg := reg) db caller accept args frame absent rows "status" "resource"
  rw [hs] at st
  have e3 : Den defs reg (.n 3) (heard db caller accept args frame absent (told rows) "resource") = some accept := eN3 _ _ _ _
  have e5 : Den defs reg (.n 5) (heard db caller accept args frame absent (told rows) "resource") = some (told rows) := eN5 _ _ _ _ _ _
  have page : Den defs reg (co [.s "http:paged", cs [.n 3, co [.s "http:said", cs [.n 5, k (.s "status")]]]])
      (heard db caller accept args frame absent (told rows) "resource") = some (Mu.tv (seen status && w)) := by
    rw [show ∀ g, co [.s "http:paged", g] = co ([.s "http:paged"] ++ [g]) from fun _ => rfl, Den_then hd]
    have : Den defs reg (cs [.n 3, co [.s "http:said", cs [.n 5, k (.s "status")]]])
        (heard db caller accept args frame absent (told rows) "resource") = some (.q #[accept, .s status]) := by
      rw [cs, eS hd.base]
      simp only [List.mapM_cons, List.mapM_nil, e3, st, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
    rw [this, Option.bind_some, Den_one hd, Den_paged hd _ _ _ hw]
  rw [Den_http hd (List.mem_of_getElem? (i := 14) rfl), answeredF, Den_if hd (heard_verb hd _ _ _ _ _ _ _ _ _), decide_eq_true rfl,
    ite_eq_left rfl, Den_if hd page]
  cases seen status && w
  · simp only [Bool.false_eq_true, ite_false]
    rw [cs, eS hd.base]
    simp only [List.mapM_cons, List.mapM_nil, st, Den_k hd, e5, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  · simp only [ite_true]
    rw [cs, eS hd.base]
    simp only [List.mapM_cons, List.mapM_nil, st, Den_k hd, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]

/-- What the app judged of a submission is answered under its status: as it is where nothing draws it, and otherwise by
the screen that the frame shows afterwards. No other status is the app's. -/
theorem answered_submit (status : String) (hs : saying rows "status" = .s status) :
    Den defs reg (.s "http:answered") (heard db caller accept args frame absent (told rows) "submit") =
      if ["200", "409", "422"].contains status then
        if veq frame phi then some (.q #[.s status, .s "object", told rows])
        else ((Den defs reg (.s "http:receipt") (heard db caller accept args frame absent (told rows) "submit")).bind
          (Den defs reg (.s "verb:navigate"))).map fun screen => .q #[.s status, .s "value", screen]
      else some (.q #[.s "500", .s "object", .q #[.q #[.s "status", .s "500"]]]) := by
  have st := heard_said hd (reg := reg) db caller accept args frame absent rows "status" "submit"
  rw [hs] at st
  have e5 : Den defs reg (.n 5) (heard db caller accept args frame absent (told rows) "submit") = some (told rows) := eN5 _ _ _ _ _ _
  rw [Den_http hd (List.mem_of_getElem? (i := 14) rfl), answeredF, Den_if hd (heard_verb hd _ _ _ _ _ _ _ _ _),
    decide_eq_false (by decide), ite_eq_right (by decide), Den_if hd (heard_verb hd _ _ _ _ _ _ _ _ _), decide_eq_true rfl,
    ite_eq_left rfl, Den_if hd (Den_among hd (v := .a status) st (["200", "409", "422"].map .a)), any_atoms]
  cases ["200", "409", "422"].contains status
  · simp only [Bool.false_eq_true, ite_false]; exact Den_k hd _ _
  simp only [ite_true]
  have none_ : Den defs reg (co [.s "null", .n 3, .n 4]) (heard db caller accept args frame absent (told rows) "submit") =
      some (Mu.tv (veq frame phi)) := by
    have e4 : Den defs reg (.n 4) (heard db caller accept args frame absent (told rows) "submit") = some (.q #[.s "submit", args, frame, absent]) :=
      eN4 _ _ _ _ _
    have e3 : Den defs reg (.n 3) (.q #[.s "submit", args, frame, absent]) = some frame := eN3 _ _ _ _
    simp only [co, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, e4, e3]
    cases frame with
    | q l =>
      obtain ⟨l⟩ := l
      rw [Den_null_v hd.toDedupDefs]
      cases l <;> rfl
    | _ => rw [eP hd.null (by decide)]; rfl
  rw [Den_if hd none_]
  cases veq frame phi
  · simp only [Bool.false_eq_true, ite_false]
    rw [cs, eS hd.base]
    simp only [List.mapM_cons, List.mapM_nil, st, Den_k hd, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      show co [.s "verb:navigate", .s "http:receipt"] = co ([.s "verb:navigate"] ++ [.s "http:receipt"]) from rfl, Den_then hd,
      show Den defs reg (co [.s "verb:navigate"]) = Den defs reg (.s "verb:navigate") from funext (Den_one hd _)]
    cases (Den defs reg (.s "http:receipt") (heard db caller accept args frame absent (told rows) "submit")).bind
      (Den defs reg (.s "verb:navigate")) <;> rfl
  · simp only [ite_true]
    rw [cs, eS hd.base]
    simp only [List.mapM_cons, List.mapM_nil, st, Den_k hd, e5, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]

/-- Every other verb's answer is a value. -/
theorem answered_else (out : V) (verb : String) (hr : verb ≠ "resource") (hs : verb ≠ "submit") :
    Den defs reg (.s "http:answered") (heard db caller accept args frame absent out verb) =
      some (.q #[.s "200", .s "value", out]) := by
  have e5 : Den defs reg (.n 5) (heard db caller accept args frame absent out verb) = some out := eN5 _ _ _ _ _ _
  rw [Den_http hd (List.mem_of_getElem? (i := 14) rfl), answeredF, Den_if hd (heard_verb hd _ _ _ _ _ _ _ _ _), decide_eq_false hr,
    ite_eq_right (by decide), Den_if hd (heard_verb hd _ _ _ _ _ _ _ _ _), decide_eq_false hs, ite_eq_right (by decide), cs, eS hd.base]
  simp only [List.mapM_cons, List.mapM_nil, Den_k hd, e5, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]

/-- The last of some forms after the others. -/
theorem Den_path {f g x y z : V} (hf : Den defs reg f x = some y) (hg : Den defs reg g y = some z) :
    Den defs reg (co [g, f]) x = some z := by
  rw [show co [g, f] = co ([g] ++ [f]) from rfl, Den_then hd, hf, Option.bind_some, Den_one hd, hg]

theorem Den_tail (a : V) (l : List V) : Den defs reg (.s "tl") (.q (a :: l).toArray) = some (.q l.toArray) := by
  rw [eP hd.base.tl (by decide)]; simp [primOr, Mu.prim, Mu.seq]

theorem Den_before {f g x v : V} {l : List V} (hf : Den defs reg f x = some v) (hg : Den defs reg g x = some (.q l.toArray)) :
    Den defs reg (co [.s "apndl", cs [f, g]]) x = some (.q (v :: l).toArray) := by
  have : Den defs reg (cs [f, g]) x = some (.q #[v, .q l.toArray]) := by
    rw [cs, eS hd.base]
    simp only [List.mapM_cons, List.mapM_nil, hf, hg, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  exact Den_path hd this (Den_apndl_v hd.toDedupDefs _ _)

/-- What a screen says of a submission's answer: of a move, or of a change to what a path names. -/
theorem receipt_moved (collection id move fields from_ : V) (hc : isAtomV collection = true) :
    Den defs reg (.s "http:receipt") (heard db caller accept (.q #[collection, id, move, fields]) (.q #[from_]) absent (told rows) "submit") =
      some (.q #[db, caller, from_, .q #[saying rows "outcome", move, saying rows "details"], told rows]) := by
  have o := heard_said hd (reg := reg) db caller accept (.q #[collection, id, move, fields]) (.q #[from_]) absent rows "outcome" "submit"
  have w := heard_said hd (reg := reg) db caller accept (.q #[collection, id, move, fields]) (.q #[from_]) absent rows "details" "submit"
  generalize hx : heard db caller accept (.q #[collection, id, move, fields]) (.q #[from_]) absent (told rows) "submit" = x at o w
  have e1 : Den defs reg (.n 1) x = some db := by rw [← hx]; exact eN1 _ _
  have e2 : Den defs reg (.n 2) x = some caller := by rw [← hx]; exact eN2 _ _ _
  have e4 : Den defs reg (.n 4) x = some (.q #[.s "submit", .q #[collection, id, move, fields], .q #[from_], absent]) := by
    rw [← hx]; exact eN4 _ _ _ _ _
  have e5 : Den defs reg (.n 5) x = some (told rows) := by rw [← hx]; exact eN5 _ _ _ _ _ _
  have args_ : Den defs reg (co [.n 2, .n 4]) x = some (.q #[collection, id, move, fields]) := Den_path hd e4 (eN2 _ _ _)
  have arg : ∀ (i : Int) (v : V), Den defs reg (.n i) (.q #[collection, id, move, fields]) = some v →
      Den defs reg (co [.n i, .n 2, .n 4]) x = some v := fun i v h => by
    rw [show co [.n i, .n 2, .n 4] = co ([.n i, .n 2] ++ [.n 4]) from rfl, Den_then hd, e4, Option.bind_some]
    exact Den_path hd (eN2 _ _ _) h
  have frame_ : Den defs reg (co [.n 1, .n 3, .n 4]) x = some from_ := by
    rw [show co [.n 1, .n 3, .n 4] = co ([.n 1, .n 3] ++ [.n 4]) from rfl, Den_then hd, e4, Option.bind_some]
    exact Den_path hd (eN3 _ _ _ _) (eN1 _ _)
  have atom : Den defs reg (co [.s "atom", co [.n 1, .n 2, .n 4]]) x = some (Mu.tv true) := by
    rw [← hc]; exact Den_path hd (arg 1 _ (eN1 _ _)) (Den_atom hd.toDedupDefs _)
  have third := arg 3 _ (eN3 _ _ _ _)
  rw [Den_http hd (List.mem_of_getElem? (i := 13) rfl), receiptF, Den_if hd atom, ite_eq_left rfl, cs, eS hd.base]
  simp only [List.mapM_cons, List.mapM_nil, e1, e2, e5, frame_, cs, eS hd.base, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, Option.map_some]
  simp only [cs] at o w
  simp only [o, w, third, Option.bind_some, Option.map_some]

/-- The same of an entity that was edited: the screen stands at the address that the answer says. -/
theorem receipt_edited (path op witness fields s to : V) (rest : List V) (hc : isAtomV path = false) :
    Den defs reg (.s "http:receipt")
        (heard db caller accept (.q #[path, op, witness, fields]) (.q #[.q (s :: to :: rest).toArray]) absent (told rows) "submit") =
      some (.q #[db, caller, .q (s :: saying rows "path" :: rest).toArray, .q #[saying rows "outcome", op, saying rows "details", .s "crud", witness], told rows]) := by
  have p := heard_said hd (reg := reg) db caller accept (.q #[path, op, witness, fields]) (.q #[.q (s :: to :: rest).toArray]) absent rows "path" "submit"
  have o := heard_said hd (reg := reg) db caller accept (.q #[path, op, witness, fields]) (.q #[.q (s :: to :: rest).toArray]) absent rows "outcome" "submit"
  have w := heard_said hd (reg := reg) db caller accept (.q #[path, op, witness, fields]) (.q #[.q (s :: to :: rest).toArray]) absent rows "details" "submit"
  generalize hx : heard db caller accept (.q #[path, op, witness, fields]) (.q #[.q (s :: to :: rest).toArray]) absent (told rows) "submit" = x
    at p o w
  have e1 : Den defs reg (.n 1) x = some db := by rw [← hx]; exact eN1 _ _
  have e2 : Den defs reg (.n 2) x = some caller := by rw [← hx]; exact eN2 _ _ _
  have e4 : Den defs reg (.n 4) x =
      some (.q #[.s "submit", .q #[path, op, witness, fields], .q #[.q (s :: to :: rest).toArray], absent]) := by
    rw [← hx]; exact eN4 _ _ _ _ _
  have e5 : Den defs reg (.n 5) x = some (told rows) := by rw [← hx]; exact eN5 _ _ _ _ _ _
  have arg : ∀ (i : Int) (v : V), Den defs reg (.n i) (.q #[path, op, witness, fields]) = some v →
      Den defs reg (co [.n i, .n 2, .n 4]) x = some v := fun i v h => by
    rw [show co [.n i, .n 2, .n 4] = co ([.n i, .n 2] ++ [.n 4]) from rfl, Den_then hd, e4, Option.bind_some]
    exact Den_path hd (eN2 _ _ _) h
  have frame_ : Den defs reg (co [.n 1, .n 3, .n 4]) x = some (.q (s :: to :: rest).toArray) := by
    rw [show co [.n 1, .n 3, .n 4] = co ([.n 1, .n 3] ++ [.n 4]) from rfl, Den_then hd, e4, Option.bind_some]
    exact Den_path hd (eN3 _ _ _ _) (eN1 _ _)
  have atom : Den defs reg (co [.s "atom", co [.n 1, .n 2, .n 4]]) x = some (Mu.tv false) := by
    rw [← hc]; exact Den_path hd (arg 1 _ (eN1 _ _)) (Den_atom hd.toDedupDefs _)
  have second := arg 2 _ (eN2 _ _ _)
  have third := arg 3 _ (eN3 _ _ _ _)
  have stacks : Den defs reg (co [.n 1, co [.n 1, .n 3, .n 4]]) x = some s := Den_path hd frame_ (eN1 _ _)
  have after : Den defs reg (co [.s "tl", .s "tl", co [.n 1, .n 3, .n 4]]) x = some (.q rest.toArray) := by
    rw [show co [.s "tl", .s "tl", co [.n 1, .n 3, .n 4]] = co ([.s "tl", .s "tl"] ++ [co [.n 1, .n 3, .n 4]]) from rfl,
      Den_then hd, frame_, Option.bind_some]
    exact Den_path hd (Den_tail hd _ _) (Den_tail hd _ _)
  have whole := Den_before hd stacks (Den_before hd p after)
  rw [Den_http hd (List.mem_of_getElem? (i := 13) rfl), receiptF, Den_if hd atom, ite_eq_right (by decide), cs, eS hd.base]
  simp only [cs] at o w whole
  simp only [List.mapM_cons, List.mapM_nil, e1, e2, e5, cs, eS hd.base, Den_k hd, whole, o, w, second, third, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, Option.map_some]

end answer

end asked

end Http
end Core
