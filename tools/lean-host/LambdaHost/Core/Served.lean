import LambdaHost.Core.KeyedCost
import LambdaHost.Core.Written
/-
THE TABLE AN APP IS SERVED FROM. A host reads lambda/base and then the app's own text, and runs the mu over the table
the two make. The theorems about an app's forms are over tables that extend coreTable, the definitions of lambda/base
the core names as Lean read them when the theorems were proved (OnBase). serve is what the census runs before it prints:
it reads lambda/base as it stands beside the hosts now, puts the app's definitions on it, and refuses unless the table
so made holds every definition of coreTable as proved, gives no name the mu resolves itself (coreB), and leaves the
functions the app asks of its host to the host (asksHost), and holds the store's driver as it is proved
(Core.SqliteDriver). So for what it does print (serve_means): the text is read as
definitions, the table they make on lambda/base extends coreTable, and each name the app is served under means, over
that table, the value the compile was given for it.
-/
namespace Core
open Mu Algebra

/-! ## A table extends coreTable: decided -/

/-- Whether the mu resolves a name by a definition alone: it is not apply, no form and no primitive. -/
def freshB (k : String) : Bool := k != "apply" && !forms.contains k && (Mu.prim k (.q #[])).isNone

theorem prim_isNone (k : String) (x y : V) : (Mu.prim k x).isNone = (Mu.prim k y).isNone := by
  unfold Mu.prim
  split <;> rfl

theorem fresh_of {k : String} (h : freshB k = true) : Unresolved (fun _ => none) k := by
  simp only [freshB, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at h
  exact ⟨h.1.1, h.1.2, fun x => Option.isNone_iff_eq_none.mp ((prim_isNone k x _).trans h.2), rfl⟩

/-- Whether a table holds each definition of coreTable as it is there, and any other only of a name the mu resolves by a
definition alone. -/
def coreB (t : Defs) : Bool :=
  (coreTable.toList.all fun p => match t[p.1]? with
    | some b => veq b p.2
    | none => false) &&
  t.toList.all fun p => coreTable.contains p.1 || freshB p.1

theorem onBase_of {t : Defs} (h : coreB t = true) : OnBase t := by
  rw [coreB, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  intro k
  cases hk : coreTable[k]? with
  | some v =>
    have := h.1 (k, v) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hk)
    simp only at this
    split at this
    · rename_i b hb
      exact .inl (by rw [hb, eq_of_veq _ _ this])
    · cases this
  | none =>
    cases ht : t[k]? with
    | none => exact .inl rfl
    | some b =>
      have := h.2 (k, b) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ht)
      simp only [Std.HashMap.contains_eq_isSome_getElem?, hk, Option.isSome_none, Bool.false_or] at this
      exact .inr ⟨rfl, fresh_of this⟩

/-- A table that extends coreTable leaves the mu's forms to it, with CONS and CONST as lambda/base has them. -/
theorem OnBase.plain {t : Defs} (h : OnBase t) : Plain t where
  toBase := h.baseDefs.base
  insert := h.baseDefs.insert
  while_ := h.baseDefs.while_
  apndl := h.baseDefs.apndl
  atKey := h.keyedDefs.at_key.trans (congrArg some at_key_body)
  hasKey := h.keyedDefs.has_key.trans (congrArg some has_key_body)

/-! ## What the census prints -/

/-- A file's statements, where each of them is its own: a file that stands for others' is refused. -/
def whole (ss : List Text.Stmt) : Bool := ss.all fun
  | .part _ => false
  | _ => true

/-- The registered functions an app asks of its host: its store, the network, a mailbox and the time. A definition of one
would answer in the host's place, since the mu resolves a definition first. -/
def asksHost : List String := ["sqlite:query", "sqlite:program", "fetch", "mbox", "clock"]

/-- Whether a table holds these definitions as they are here. -/
def holdsB (made : Defs) (ps : List (String × V)) : Bool := ps.all fun p => match made[p.1]? with
  | some b => veq b p.2
  | none => false

theorem holds_of {made : Defs} {ps : List (String × V)} (h : holdsB made ps = true) : ∀ p ∈ ps, made[p.1]? = some p.2 := by
  intro p hp
  have := List.all_eq_true.mp h p hp
  split at this
  · rename_i b hb
    rw [hb, eq_of_veq _ _ this]
  · cases this

/-- The definitions an app is to be served as, over what the text of lambda/base and the store's driver says and the table
that makes: refused where a name is written twice or a number is past the mu's, where the table both make does not extend
coreTable or defines a function that is asked of the host, and where it does not hold the driver's definitions. -/
def admittedOver (driver : List (String × V)) (bs : List Text.Stmt) (base : Defs) (ds : List (String × V)) : Except String (List (String × V)) :=
  let made := table base (ds.map fun d => .def d.1 d.2)
  if !whole bs then throw "lambda/base names other files"
  else if !servable ds then throw "a definition's name is written twice, or a number is past 64 bits"
  else if !coreB made then
    throw "lambda/base with the app's definitions does not hold the definitions the core is proved over"
  else if asksHost.any made.contains then
    throw "lambda/base or the app defines a function that is asked of the host"
  else if !holdsB made driver then
    throw "the store's driver does not say what it is proved to answer"
  else pure ds

/-- What lambda/base's text says and the table it makes, or nothing where the text is not of lambda's grammar. -/
def baseOf (baseText : String) : Except String (List Text.Stmt × Defs) :=
  match Text.file baseText with
  | none => throw "lambda/base is not of lambda's grammar"
  | some bs => pure (bs, table {} bs)

/-- The definitions an app is to be served as, over lambda/base's text (baseOf, admittedOver). -/
def admitted (driver : List (String × V)) (baseText : String) (ds : List (String × V)) : Except String (List (String × V)) :=
  match baseOf baseText with
  | .error why => .error why
  | .ok (bs, base) => admittedOver driver bs base ds

/-- The definitions said, written with their forms shared (rows), where they are admitted. -/
def serve (driver : List (String × V)) (cut : Nat) (baseText : String) (said : List (String × (Unit → V))) : Except String (List (String × V)) :=
  admitted driver baseText (rows cut said)

/-- What serving asks of the text an app is served as, over the text of lambda/base: read by lambda's grammar, the two
make a table that extends the core's definitions, leaves what is asked of the host to the host and holds the store's
driver, over which each name the app is given a value for means that value. -/
def ServedAs (driver : List (String × V)) (reg : Reg) (baseText appText : String) (said : List (String × V)) : Prop :=
  ∃ bs ss, Text.file baseText = some bs ∧ Text.file appText = some ss ∧
    OnBase (table (table {} bs) ss) ∧ (∀ k ∈ asksHost, (table (table {} bs) ss)[k]? = none) ∧
      (∀ p ∈ driver, (table (table {} bs) ss)[p.1]? = some p.2) ∧
      ∀ p ∈ said, Den (table (table {} bs) ss) reg (.s p.1) = Den (table (table {} bs) ss) reg p.2

/-- THE PROGRAM SERVED IS THE PROGRAM PROVED. What the census prints of the definitions it is given, a line for each it
serves, is served as ServedAs says. -/
theorem serve_means {driver : List (String × V)} (reg : Reg) {cut : Nat} {baseText : String} {said : List (String × (Unit → V))}
    {ds : List (String × V)} (h : serve driver cut baseText said = .ok ds) :
    ServedAs driver reg baseText (String.join (ds.map fun d => Text.line d.1 d.2)) (said.map fun p => (p.1, p.2 ())) := by
  unfold serve admitted baseOf at h
  cases hb : Text.file baseText with
  | none => rw [hb] at h; cases h
  | some bs =>
    rw [hb] at h
    simp only [pure, Except.pure, admittedOver] at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i hs
    split at h
    · cases h
    rename_i hc
    split at h
    · cases h
    rename_i ha
    split at h
    · cases h
    rename_i hv
    injection h with h
    subst h
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hs hc hv
    obtain ⟨ss, hss, hm⟩ := served_means hs
    have he : ss = (rows cut said).map fun d => .def d.1 d.2 := by
      rw [servable, Bool.and_eq_true, List.all_eq_true] at hs
      have written : Text.file (appText (rows cut said)) = some ((rows cut said).map fun d => .def d.1 d.2) :=
        Text.read_written _ hs.2
      exact Option.some.inj (hss.symm.trans written)
    have ho := onBase_of hc
    rw [← he] at ho ha hv
    refine ⟨bs, ss, hb, hss, ho, fun k hk => ?_, holds_of hv, fun p hp => ?_⟩
    · cases hv : (table (table {} bs) ss)[k]? with
      | none => rfl
      | some v =>
        exact absurd (List.any_eq_true.mpr ⟨k, hk, by rw [Std.HashMap.contains_eq_isSome_getElem?, hv]; rfl⟩) ha
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hm _ reg ho.plain q hq

end Core
