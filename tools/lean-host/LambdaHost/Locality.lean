import LambdaHost.Steps

/-
WHAT A RUN ASKS, AND THAT NOTHING ELSE COUNTS.

A step of the mu looks at one name at most, and asks one registered function at most (a query of the store is one). So
a run of k steps reads at most k definitions and asks at most k questions, and wherever those definitions and answers
are the same, it takes the same k steps to the same answer (Steps.asked). What else the program defines, and what else
the store holds, has no part in what a command costs: a schema can grow by any readings and a store by any facts, and
the count of a command that reaches none of them stays as it was.
-/

namespace Steps
open Mu Algebra

/-- A program and what its registered functions answer. -/
abbrev Env := Defs × Reg

/-- Two programs agree on the names in N and on the questions in Q. -/
def Alike (D₀ D : Env) (N : List String) (Q : List (String × V)) : Prop :=
  (∀ n ∈ N, D.1[n]? = D₀.1[n]?) ∧ ∀ p ∈ Q, (D.2 p.1).map (· p.2) = (D₀.2 p.1).map (· p.2)

/-- What a counts at D₀, b counts at every program that is like it in as many names and questions as there are steps. -/
def Asks (D₀ : Env) {α : Type} (a : CM α) (b : ReaderT Env CM α) : Prop :=
  ∀ s v s', a s = .ok (v, s') → ∃ N Q, N.length + s ≤ s' ∧ Q.length + s ≤ s' ∧
    ∀ D, Alike D₀ D N Q → b D s = .ok (v, s')

theorem Alike.append {D₀ D : Env} {N N' : List String} {Q Q' : List (String × V)}
    (h : Alike D₀ D (N ++ N') (Q ++ Q')) : Alike D₀ D N Q ∧ Alike D₀ D N' Q' :=
  ⟨⟨fun n hn => h.1 n (List.mem_append_left _ hn), fun p hp => h.2 p (List.mem_append_left _ hp)⟩,
    fun n hn => h.1 n (List.mem_append_right _ hn), fun p hp => h.2 p (List.mem_append_right _ hp)⟩

theorem CM_bind {α β : Type} (a : CM α) (f : α → CM β) (s : Nat) :
    (a >>= f) s = match a s with | .ok (v, s') => f v s' | .error e => .error e := by
  show (StateT.bind a f) s = _
  unfold StateT.bind
  cases h : a s with
  | error e => rfl
  | ok p => rfl

/-- What a rethrow answers is what the run it is around answered. -/
theorem caught {α : Type} (a : CM α) (name : String) (s : Nat) (r : α × Nat) :
    (tryCatch a fun e => throw (traced e name) : CM α) s = .ok r ↔ a s = .ok r := by
  show (tryCatch (a s) fun e => (throw (traced e name) : CM α) s) = _ ↔ _
  cases a s with
  | ok p => exact Iff.rfl
  | error e => exact ⟨fun h => (nomatch (show (Except.error _ : Except String (α × Nat)) = .ok r from h)), nofun⟩

/-- A run of parts that each answer at a program as the part there, answers as the run there. -/
theorem at_sim (D : Env) : Sim (ReaderT Env CM) CM (fun a b => a D = b) where
  rpure _ := rfl
  rbind {α β a b f g} h hf := by
    show (a D >>= fun w => f w D) = _
    rw [h]
    exact bind_congr hf
  rthrow _ := rfl
  rethrow {α a b} name h := by
    show (tryCatch (a D) fun e => throw (traced e name) : CM α) = _
    rw [h]

theorem asks_sim (D₀ : Env) : Sim CM (ReaderT Env CM) (fun a b => Asks D₀ a b) where
  rpure a := by
    intro s v s' h
    refine ⟨[], [], ?_, ?_, fun D _ => ?_⟩
    · cases h; simp
    · cases h; simp
    · exact h
  rbind {α β a b f g} h hf := by
    intro s v s' e
    rw [CM_bind] at e
    cases ha : a s with
    | error m => rw [ha] at e; cases e
    | ok p =>
      obtain ⟨w, t⟩ := p
      rw [ha] at e
      obtain ⟨N, Q, hN, hQ, hD⟩ := h s w t ha
      obtain ⟨N', Q', hN', hQ', hD'⟩ := hf w t v s' e
      refine ⟨N ++ N', Q ++ Q', by simp only [List.length_append]; omega, by simp only [List.length_append]; omega,
        fun D hl => ?_⟩
      obtain ⟨l, r⟩ := hl.append
      show (b D >>= fun w => g w D) s = _
      rw [CM_bind, hD D l]
      exact hD' D r
  rthrow e := by
    intro s v s' h
    cases h
  rethrow {α a b} name h := by
    intro s v s' e
    obtain ⟨N, Q, hN, hQ, hD⟩ := h s v s' ((caught a name s _).mp e)
    exact ⟨N, Q, hN, hQ, fun D l => (caught (b D) name s _).mpr (hD D l)⟩

/-- A step that looks at a name and asks a question, each at most once, and goes on alike where they are the same. -/
theorem Asks.step {D₀ : Env} {α : Type} {a : CM α} {b c : ReaderT Env CM α} (N : List String) (Q : List (String × V))
    (hN : N.length ≤ 1) (hQ : Q.length ≤ 1) (h : Asks D₀ a b) (e : ∀ D, Alike D₀ D N Q → c D = b D) :
    Asks D₀ (count >>= fun _ => a) (fun D => count >>= fun _ => c D) := by
  intro s v s' ha
  rw [CM_bind] at ha
  obtain ⟨N', Q', hN', hQ', hD⟩ := h (s + 1) v s' ha
  refine ⟨N ++ N', Q ++ Q', by simp only [List.length_append]; omega, by simp only [List.length_append]; omega,
    fun D hl => ?_⟩
  obtain ⟨l, r⟩ := hl.append
  show (count >>= fun _ => c D) s = _
  rw [CM_bind, e D l]
  exact hD D r

/-- The name a sequence is applied by, where it is one. -/
def headOf (form : Array V) : List String := match form[0]! with | .s h => [h] | _ => []

/-- Whether the program defines it. -/
def isDefined (defs : Defs) (form : Array V) : Bool := match form[0]! with | .s h => defs.contains h | _ => false

/-- A sequence applied, its parts by ap, where the program defines the name it is applied by or not. -/
def forms {m : Type → Type} [Monad m] [MonadExcept String m] (ap : V → V → m V) (c : Bool) (fuel : Nat)
    (form : Array V) (x : V) : m V := do
  if form.size == 0 then throw "expected sequence, got <>"
  match form[0]! with
  | .s h =>
    if c then ap form[0]! (.q #[.q form, x])
    else match h with
      | "COMP" => compose ap form (form.size - 1) x
      | "COND" => do
          if isT (← ap form[1]! x) then ap form[2]! x else ap form[3]! x
      | "ALPHA" => do pure (.q (← (← seq x).mapM fun e => ap form[1]! e))
      | "INSERT" => do
          let xs ← seq x
          if xs.size == 0 then throw "INSERT on empty"
          fold ap form[1]! xs (xs.size - 1) xs[xs.size - 1]!
      | "WHILE" => iterate ap form[1]! form[2]! fuel x
      | _ => throw s!"unknown form: {h}"
  | _ => ap form[0]! (.q #[.q form, x])

theorem ev_forms {m : Type → Type} [Monad m] [MonadExcept String m] [LawfulMonad m] (defs : Defs)
    (reg : String → Option (V → m V)) (tick : m Unit) (n : Nat) (form : Array V) (x : V) :
    ev defs reg tick (n + 1) (.q form) x =
      (tick >>= fun _ => forms (ev defs reg tick n) (isDefined defs form) n form x) := by
  rw [ev.eq_4]
  refine bind_congr fun _ => ?_
  unfold forms isDefined
  cases hh : form[0]! <;> rfl

/-- What keeps a relation in its parts keeps it in a sequence applied. -/
theorem forms_sim {m₁ m₂ : Type → Type} [Monad m₁] [MonadExcept String m₁] [LawfulMonad m₁] [Monad m₂]
    [MonadExcept String m₂] [LawfulMonad m₂] {R : ∀ {α : Type}, m₁ α → m₂ α → Prop} (S : Sim m₁ m₂ R)
    {ap₁ : V → V → m₁ V} {ap₂ : V → V → m₂ V} {c : Bool} (ih : ∀ f x, R (ap₁ f x) (ap₂ f x)) (n : Nat)
    (form : Array V) (x : V) : R (forms ap₁ c n form x) (forms ap₂ c n form x) := by
  unfold forms
  split
  · dsimp only
    refine S.ite _ (S.rbind (S.rthrow _) fun _ => ?_) ?_
    all_goals
      split
      · exact ih _ _
      · split
        · exact S.compose ih _ _ _
        · exact S.rbind (ih _ _) fun _ => S.ite _ (ih _ _) (ih _ _)
        · exact S.rbind (S.seq x) fun _ => S.rbind (S.mapM_array (fun _ => ih _ _) _) fun _ => S.rpure _
        · refine S.rbind (S.seq x) fun _ => ?_
          exact S.ite _ (S.rbind (S.rthrow _) fun _ => S.fold ih _ _ _ _) (S.fold ih _ _ _ _)
        · exact S.iterate ih _ _ _ _
        · exact S.rthrow _
  · dsimp only
    exact S.ite _ (S.rbind (S.rthrow _) fun _ => ih _ _) (ih _ _)

/-- What the mu asks at D₀, by its steps. -/
theorem ev_asks (D₀ : Env) : ∀ n f x,
    Asks D₀ (evC D₀.1 D₀.2 n f x) (fun D => evC D.1 D.2 n f x)
  | 0, _, _ => by
    intro s v s' h
    rw [evC, ev.eq_1] at h
    cases h
  | n + 1, f, x => by
    have S := asks_sim D₀
    have ih := ev_asks D₀ n
    cases f with
    | n i =>
      simp only [evC, ev.eq_2]
      exact Asks.step [] [] (by simp) (by simp) (S.select i x) fun D _ => ((at_sim D).select i x).symm
    | s name =>
      simp only [evC, ev.eq_3]
      cases hd : D₀.1[name]? with
      | some body =>
        refine Asks.step [name] [] (by simp) (by simp) (S.rethrow name (ih body x)) fun D l => ?_
        have := l.1 name (by simp)
        simp only [this, hd]
        rfl
      | none =>
        by_cases ha : (name == "apply") = true
        · simp only [ha, ↓reduceIte]
          refine Asks.step (b := (Mu.pair x : ReaderT Env CM (V × V)) >>= fun p D => evC D.1 D.2 n p.1 p.2) [name] []
            (by simp) (by simp) (S.rbind (S.pair x) fun p => ih p.1 p.2) fun D l => ?_
          have := l.1 name (by simp)
          simp only [this, hd]
          show _ = ((Mu.pair x : ReaderT Env CM (V × V)) D >>= fun p => evC D.1 D.2 n p.1 p.2)
          rw [(at_sim D).pair x]
        · simp only [ha, Bool.false_eq_true, ↓reduceIte]
          cases hp : prim name x with
          | some r =>
            refine Asks.step [name] [] (by simp) (by simp) (S.ofExcept r) fun D l => ?_
            have := l.1 name (by simp)
            simp only [this, hd]
            cases r <;> rfl
          | none =>
            simp only
            cases hr : D₀.2 name with
            | none =>
              have h0 : regC D₀.2 name = none := by simp [regC, hr]
              simp only [h0]
              refine Asks.step (b := throw s!"unresolved atom: {name}") [name] [(name, x)] (by simp) (by simp)
                (S.rthrow _) fun D l => ?_
              have := l.1 name (by simp)
              have hq := l.2 (name, x) (by simp)
              simp only [hr, Option.map_none, Option.map_eq_none_iff] at hq
              have h1 : regC D.2 name = none := by simp [regC, hq]
              simp only [this, hd, h1]
              rfl
            | some g =>
              have h0 : regC D₀.2 name = some fun x => MonadExcept.ofExcept (g x) := by simp [regC, hr]
              simp only [h0]
              refine Asks.step [name] [(name, x)] (by simp) (by simp) (S.ofExcept (g x)) fun D l => ?_
              have := l.1 name (by simp)
              have hq := l.2 (name, x) (by simp)
              simp only [hr, Option.map_some, Option.map_eq_some_iff] at hq
              obtain ⟨g', hg, he⟩ := hq
              have h1 : regC D.2 name = some fun x => MonadExcept.ofExcept (g' x) := by simp [regC, hg]
              simp only [this, hd, h1, he]
              cases g x <;> rfl
    | q form =>
      simp only [evC, ev_forms]
      refine Asks.step (headOf form) [] (by unfold headOf; split <;> simp) (by simp)
        (forms_sim S (c := isDefined D₀.1 form) ih n form x) fun D l => ?_
      have hc : isDefined D.1 form = isDefined D₀.1 form := by
        unfold isDefined
        split
        · rename_i h hh
          have := l.1 h (by simp [headOf, hh])
          rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.contains_eq_isSome_getElem?, this]
        · rfl
      rw [hc]
      exact (forms_sim (at_sim D) (ap₁ := fun f x (D : Env) => evC D.1 D.2 n f x) (ap₂ := evC D.1 D.2 n)
        (c := isDefined D₀.1 form) (fun _ _ => rfl) n form x).symm

/-- **What a run asks is what it costs, and nothing else is.** A run of k steps reads at most k definitions and asks at
most k questions of its registered functions; every program that defines those names alike and is answered alike there
takes the same k steps to the same answer. -/
theorem Steps.asked {defs : Defs} {reg : Reg} {f x v : V} {k : Nat} (h : Steps defs reg f x v k) :
    ∃ (N : List String) (Q : List (String × V)), N.length ≤ k ∧ Q.length ≤ k ∧
      ∀ (defs' : Defs) (reg' : Reg), (∀ n ∈ N, defs'[n]? = defs[n]?) →
        (∀ p ∈ Q, (reg' p.1).map (· p.2) = (reg p.1).map (· p.2)) → Steps defs' reg' f x v k := by
  obtain ⟨n, hn⟩ := h
  have hr : evC defs reg n f x 0 = .ok (v, k) := by
    unfold runO run at hn
    cases he : evC defs reg n f x 0 with
    | error e => rw [he] at hn; cases hn
    | ok p => rw [he] at hn; cases hn; rfl
  obtain ⟨N, Q, hN, hQ, hD⟩ := ev_asks (defs, reg) n f x 0 v k hr
  refine ⟨N, Q, hN, hQ, fun defs' reg' h1 h2 => ⟨n, ?_⟩⟩
  have := hD (defs', reg') ⟨h1, h2⟩
  simp only [runO, run, this]
  rfl

end Steps
