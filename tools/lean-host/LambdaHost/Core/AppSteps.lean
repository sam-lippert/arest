import LambdaHost.Core.AppGives
import LambdaHost.Core.Publication

/-! # How long a write of a served app takes

The theorems before this one say what is asked of an app and of its store so that a write takes a bounded number of steps.
Here it is said of the text that the census prints: what a compile decides of an app before it writes it is enough. -/
namespace Core.Change
open Mu Algebra Made Reach Sql
open Join (JRule Leg Arg)

/-- What a compile decides of an app, its sentences and the places of its fact types before it writes its program: its rules
are stratified and each says first what it reads; each aggregate binds what it folds and answers the same whatever the order
of its values; each fact type has a name of its own; and what following a change asks is in the store, by a place that can
answer it. -/
structure Taken (A : Serve.App) (w : List (JRule × String)) (ps : List Place) : Prop where
  stratified : stratB A.whole.lv = true
  first : ∀ r ∈ A.whole.rules, Join.saidFirst r.legs = r.legs
  folds : ∀ a ∈ A.whole.aggs, Join.saidFirst a.jr.legs = a.jr.legs ∧ Join.Safe { a.jr with legs := saidOf a.jr } ∧ a.Sym ∧ a.WF
  names : Distinct A w
  stored : ∀ k j, (k, j) ∈ asked A → (sourceOf A w).lit k = false
  kinds : ∀ k ∈ [A.ik, A.kept, A.cur, A.passed], (sourceOf A w).lit k = false
  answered : (Publication.unasked (asked A) (Sql.placesOf ps)).isEmpty = true
  fits : ∀ x ∈ ps, x.fits = true

section
variable {A : Serve.App} {w : List (JRule × String)} {ps : List Place}

theorem Taken.ordered (k : Taken A w ps) : (sourceOf A w).Ordered :=
  Source.ordered_of ((stratB_iff _).mp k.stratified) k.first fun a ha => ⟨(k.folds a ha).1, (k.folds a ha).2.1, (k.folds a ha).2.2.1⟩

theorem Taken.places (k : Taken A w ps) {ft : String} {j : Option Nat} (h : (ft, j) ∈ asked A) :
    ∃ x ∈ ps, x.ft = ft ∧ ∀ i, j = some (i + 1) → ∃ c, x.reads.columns[i]? = some c := by
  have e := List.filter_eq_nil_iff.mp (List.isEmpty_iff.mp k.answered) _ h
  cases j with
  | some j =>
    have e : Sql.roleIn (Sql.widthsIn (Sql.placesOf ps)) (ft, j) = true := by simpa using e
    cases j with
    | zero => have := Sql.roleIn_at e; simp [Sql.atRole] at this
    | succ i =>
      obtain ⟨x, hx, e1, e2⟩ := Publication.role_mem (Sql.roleIn_at e)
      exact ⟨x, hx, e1, fun i' e' => by cases e'; exact e2⟩
  | none =>
    have e : (Sql.widthsIn (Sql.placesOf ps)).contains ft = true := by simpa using e
    rw [Std.HashMap.contains_eq_isSome_getElem?] at e
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp e
    rcases Sql.widthsIn_mem (Sql.placesOf ps) {} hn with m | m
    · obtain ⟨x, hx, e⟩ := List.mem_map.mp m
      exact ⟨x, hx, congrArg Prod.fst e, fun _ h => by cases h⟩
    · simp at m

theorem asks_asked : ∀ k j, (k, j) ∈ (sourceOf A w).asks → (k, j) ∈ asked A := fun _ _ h =>
  List.mem_append_left _ (List.mem_append_left _ (sourceOf_asks (w := w) ▸ h))

theorem Taken.asks (k : Taken A w ps) : (sourceOf A w).Asks fun p => p ∈ asked A := fun ft j h =>
  ⟨k.stored _ _ (asks_asked _ _ h), by cases j <;> exact asks_asked _ _ h⟩

/-- The rows that the definitions beside the rules join are fewer than a machine's sequence holds. -/
def Roomy (A : Serve.App) (w : List (JRule × String)) (role : String → Nat → List String → List (List String)) (all : String → List (List String))
    (U : List Fact) (B : Nat) : Prop :=
  ∀ q, (A.ik ≠ "" ∧ ∃ t ∈ kindsIn A, q = memberQ A.ik A.kept t) ∨ (A.passed ≠ "" ∧ q = stoodQ A.cur A.passed) →
    ∀ (S : St) N, S.2.length < 32 * B → (∀ f ∈ S.2, f ∈ U) → N.length < 32 * B → (∀ f ∈ N, f ∈ U) →
      FewOf (sourceOf A w).setting ((sourceOf A w).read role all S) N q ∧ (joinAt (sourceOf A w).setting ((sourceOf A w).read role all S) N q).length < 2 ^ 62

/-- The definitions that a compile writes beside the rules run as what they give is said. -/
theorem Taken.given (k : Taken A w ps) {J : Calc} (hJ : Steady J) {db : Obj} {wide : String → Option Nat} {O : Fact → Prop} {F U : List Fact} {B : Nat}
    {role : String → Nat → List String → List (List String)} {all : String → List (List String)} (a : Stored J (fun p => p ∈ asked A) db wide O role all)
    (hF : ∀ f, f ∈ F ↔ O f) (ask : J.Std "change:ask" askF) (held : J.Std "change:held" heldF) (top : B ≤ 2 ^ 52) (room : Roomy A w role all U B) :
    (sourceOf A w).Given J db (givesOf A w fun S => (sourceOf A w).read role all S) U B := by
  intro p hp S N h1 h2 hS h3 hN
  have rd := reader_in hJ a ask held (sourceOf A w).lits_lit hF (asks := asked A) (fun ft j h => ⟨k.stored _ _ h, by cases j <;> exact h⟩) (S := S) (by omega) (by omega)
  have ll := lits_lists (pop_lists (D := sourceOf A w) hF S)
  have free : ∀ ft ∈ [A.ik, A.kept, A.cur, A.passed], (sourceOf A w).setting.lits.contains ft = false := fun ft h => by rw [lit_contains]; exact k.kinds ft h
  have em : ∀ s : String, s ≠ "" → s.isEmpty = false := fun s h => by simpa [String.isEmpty_iff] using h
  rcases mem_given.mp hp with ⟨n, t, ht, rfl⟩ | ⟨n, rfl⟩
  · show J.R (memberF _ _ _ t (under' A t)) _ (popObj (givesOf A w _ S (memberF _ _ _ t (under' A t)) N))
    rw [givesOf_member]
    obtain ⟨few, short⟩ := room _ (.inl ⟨n, t, ht, rfl⟩) S N h2 hS h3 hN
    refine member_run hJ rd ll ?_ (free _ (by simp)) few short
    simp [asked, em _ n]
  · show J.R (stoodF _ _ _) _ (popObj (givesOf A w _ S (stoodF _ _ _) N))
    rw [givesOf_stood]
    obtain ⟨few, short⟩ := room _ (.inr ⟨n, rfl⟩) S N h2 hS h3 hN
    refine stood_run hJ rd ?_ ?_ (free _ (by simp)) (free _ (by simp)) few short <;> simp [asked, em _ n]

/-- **How long a write of a served app takes is bounded by the app and by what the change reaches.** The census prints an
app's definitions (serve) with those that follow a change and the places of its fact types among them, and a host reads that
text after lambda/base and the store's driver. Then there are numbers (more, and those of the pace) that the text alone
fixes, so that, whatever SQLite holds and whatever is changed, the program answers the difference between the model of what
was entered and the model of what is entered now, each gained fact once, in at most 2 * stepsK steps: a number made of the
app, of how many facts the change can reach and how much the longest of them holds (B, u), and of how much the store answers
for the values it is asked (answers). How many facts the store holds stands nowhere in it, unless the app reads a fact type
as a whole. -/
theorem served_steps (reg : Reg) (k : Taken A w ps) {cut : Nat} {baseText : String} {said : List (String × (Unit → V))} {ds : List (String × V)}
    (h : serve Sql.driver cut baseText said = .ok ds) {bs ss : List Text.Stmt} (hbs : Text.file baseText = some bs)
    (hss : Text.file (String.join (ds.map fun d => Text.line d.1 d.2)) = some ss)
    (changes : ∀ p ∈ (sourceOf A w).definitions, p ∈ said) (places : ∀ x ∈ ps, (Files.named x.ft, fun _ => madeV "kind:table" x.obj) ∈ said) :
    ∃ more slow : String → Nat, ∀ (answers : Nat → Nat) (up : ∀ {a b}, a ≤ b → answers a ≤ answers b) {db : Obj} {wide : String → Option Nat} {O : Fact → Prop}
      {role : String → Nat → List String → List (List String)} {all : String → List (List String)}
      (_ : Publication.Stored (table (table {} bs) ss) reg ps db wide O role all)
      (_ : ∀ ft j, (ft, some (j + 1)) ∈ asked A → ∀ xs : List String, mass (.q ((role ft j xs).map row)) ≤ answers (mass (.q (xs.map .a))))
      (_ : ∀ ft, (ft, none) ∈ asked A → mass (.q ((all ft).map row)) ≤ answers 0)
      {F U W : List Fact} (_ : ∀ f, f ∈ F ↔ O f) {E0 E M0 M : Fact → Prop} (_ : Entered A w E M M0) (_ : (sourceOf A w).Closed O U W) {B u lim : Nat} (_ : B ≤ 2 ^ 52)
      (_ : (sourceOf A w).Room role all ((sourceOf A w).family role all O E F (givesOf A w fun S => (sourceOf A w).read role all S)) U W B)
      (_ : Roomy A w role all U B) (_ : ∀ f ∈ U, mass f.obj ≤ u) (_ : ∀ ft, (sourceOf A w).level ft < lim) (_ : lim < 2 ^ 59) {S : St}
      (_ : ∀ x, S.holds O x ↔ M0 x) (_ : (sourceOf A w).app.Model E0 M0) (_ : (sourceOf A w).app.Model E M) (_ : ∀ x ∈ S.2, x ∈ U) (_ : ∀ x ∈ S.1, x ∈ U)
      (_ : U.length < B) (_ : W.length < B) (_ : S.1.length < 2 * B) (_ : S.2.length < 2 * B) {L G : List Fact} (_ : L.length < 2 * B)
      (_ : G.Nodup) (_ : ∀ x, x ∈ L ↔ E0 x ∧ ¬ E x) (_ : ∀ x, x ∈ G ↔ E x ∧ ¬ E0 x) (_ : (∀ x ∈ L, x ∈ U) ∧ ∀ x ∈ G, x ∈ U),
      ∃ (lost gained : List Fact) (n : Nat),
        n ≤ 2 * (sourceOf A w).stepsK more (fun _ => 2) (Sql.pace (table (table {} bs) ss) reg ps slow answers up) (mass db) B u lim ∧
          Steps.Steps (table (table {} bs) ss) reg (.s "change:follow") (Obj.q [stateO db S.1 S.2, popObj L, popObj G]).toV (Obj.q [popObj lost, popObj gained]).toV n ∧
            gained.Nodup ∧ (∀ x, x ∈ lost ↔ M0 x ∧ ¬ M x) ∧ ∀ x, x ∈ gained ↔ M x ∧ ¬ M0 x := by
  have takes := serve_takes reg h hbs hss
  obtain ⟨bs', ss', h1, h2, hB, host, driven, _⟩ := serve_means reg h
  obtain rfl := Option.some.inj (hbs.symm.trans h1)
  obtain rfl := Option.some.inj (hss.symm.trans h2)
  have inn : (sourceOf A w).In (table (table {} bs) ss) reg := ⟨fun p hp => takes p (changes p hp), ext_some hB Files.made_core⟩
  have drives : Sql.Drives (table (table {} bs) ss) reg ps :=
    ⟨driven, host _ (by decide), fun x hx => ⟨k.fits x hx, takes _ (places x hx)⟩⟩
  obtain ⟨slow, looked⟩ := Sql.sqlite_looked hB drives
  obtain ⟨more, t1, t2⟩ := Source.In.takes hB inn (reg := reg)
  have o := Source.ordered (sourceOf_formed A w) more fun _ => 2
  refine ⟨more, slow, ?_⟩
  intro answers up db wide O role all store few whole F U W hF E0 E M0 M en closed B u lim top room roomy small high limits S before old new hS hS0 fewU fewW fewS fewS' L G fewL once hL hG hU
  have a := looked answers up (Pl := fun p => p ∈ asked A) store
    (fun ft j h => by obtain ⟨x, hx, e, c⟩ := k.places h; exact ⟨x, hx, e, c _ rfl⟩) (fun ft h => by obtain ⟨x, hx, e, _⟩ := k.places h; exact ⟨x, hx, e⟩) few whole
  have std : ∀ d ∈ ((sourceOf A w).layers more fun _ => 2).mids.flatten,
      (paying (table (table {} bs) ss) reg ((sourceOf A w).tariff more (fun _ => 2) (Sql.pace (table (table {} bs) ss) reg ps slow answers up) (mass db) B u lim) B (Source.heldM (mass db) B u lim)).Std d.name d.form :=
    fun d hd => mid_std o hd (t1 d hd)
  have st := stored_of o a (rounds := B) (M := Source.heldM (mass db) B u lim)
  have given := k.given (layers_steady o hB) st hF (std _ List.mem_cons_self) (std _ (List.mem_cons_of_mem _ List.mem_cons_self)) top roomy
  have gives := sourceOf_gives st hF k.names en k.kinds new
  obtain ⟨lost, gained, n, le, run, rest⟩ := write_steps hB o t1 t2 k.ordered (sourceOf_named k.names) (fun p hp => (k.folds _ (folds_mem p hp)).2.2.2) a hF k.asks gives closed top room given
    small high limits before old new hS hS0 fewU fewW fewS fewS' fewL once hL hG hU
  obtain ⟨m, hm, run⟩ := (Source.In.five inn).2.2.2.2 _ _ _ run
  exact ⟨lost, gained, m, by omega, run, rest⟩

end
end Core.Change
