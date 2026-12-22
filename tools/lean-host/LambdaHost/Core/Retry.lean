import LambdaHost.Core.Compare

/-
A REQUEST IS TRIED AGAIN WHERE THAT IS SAFE. The paper leaves delivery and retry to registered platform mechanisms;
the registered fetch only sends, once, and says what came of it. Whether to ask again is decided here, for every request
the core makes: a Source's page, a federated document's update and the call a Transition performs.

An attempt comes to one of four things. It was answered. It was lost: it may have arrived, and no useful answer came
back (none at all, or a status that says to try later). It was unreached: no connection was made. Or it was unsent: this
host cannot send it as things stand, as where it holds no key for the credential. An unreached request is asked again
whatever it does, since nothing arrived. A lost one is asked again only where asking twice does what asking once does,
which the caller says. The other two are not asked again.

Each further attempt follows a pause, which the core states and fetch waits before it sends. The attempts are bounded by
the list of pauses, so a request costs at most one attempt more than there are pauses.
-/
namespace Core.Retry
open Core
open Core.Compare (eqF)

inductive Kind where
  | answered | lost | unreached | unsent
  deriving DecidableEq, Repr

def Kind.text : Kind → String
  | .answered => "answered"
  | .lost => "lost"
  | .unreached => "unreached"
  | .unsent => "unsent"

def Kind.obj (k : Kind) : Obj := .a k.text

/-- Whether the request may have arrived. -/
def Kind.arrived : Kind → Bool
  | .answered | .lost => true
  | .unreached | .unsent => false

/-- The statuses that ask for another attempt: a timeout, too early, too many requests, and a server or gateway that
failed. -/
def later : List String := ["408", "425", "429", "500", "502", "503", "504"]

/-- The milliseconds before each further attempt. -/
def pauses : List Nat := [1000, 3000]

/-- The milliseconds before each further reading of an answer that does not yet hold what it yields. -/
def rereads : List Nat := List.replicate 6 10000

/-- ⟨context, ⟨status, text, address⟩⟩ to what became of the attempt. fetch answers status 0 where no answer came, and
its text then says where the request stopped, if it was before it was sent. -/
def kindF (db : Form) : Form :=
  let status := .comp (.sel 1) (.sel 2)
  let why := "SELECT CASE WHEN ?1 LIKE 'not sent: %' THEN 'unsent' WHEN ?1 LIKE 'not reached: %' THEN 'unreached' " ++
    "ELSE 'lost' END"
  .cond (eqF status (.const (.a "0")))
    (.comp (.sel 1) (.comp (.sel 1) (.comp (.prim "sqlite:query")
      (listF [.comp db (.sel 1), .const (.a why), listF [.comp (.sel 2) (.sel 2)]]))))
    (.cond (.comp (.prim "member") (.pair status (.const (.q (later.map .a))))) (.const Kind.lost.obj)
      (.const Kind.answered.obj))

/-- Over ⟨.., kind at i, ..⟩: whether the attempt may have arrived. -/
def arrivedF (i : Nat) : Form :=
  .comp (.prim "not") (.comp (.prim "member")
    (.pair (.sel i) (.const (.q [Kind.unreached.obj, Kind.unsent.obj]))))

/-- ⟨context, answer, whether an earlier attempt may have arrived⟩ to the state ⟨context, answer, kind, whether any
attempt may have arrived⟩. -/
def lookF (kind : Form) : Form :=
  .comp (listF [.sel 1, .sel 2, .sel 4, .cond (arrivedF 4) (.const T) (.sel 3)])
    (listF [.sel 1, .sel 2, .sel 3, .comp kind (.pair (.sel 1) (.sel 2))])

/-- One further attempt: where the state calls for it, the answer in hand is kept, and the request is asked again after
the pause. -/
def stepF (kind keep : Form) (ask : Nat → Form) (s : Form × Nat) : Form :=
  .cond s.1 (.comp (lookF kind) (listF [.sel 1, .comp (.sel 2) (.pair keep (.comp (ask s.2) (.sel 1))), .sel 4]))
    (.prim "id")

/-- The context to the state its last attempt leaves. -/
def triesF (kind keep first : Form) (ask : Nat → Form) (steps : List (Form × Nat)) : Form :=
  steps.foldl (fun f s => .comp (stepF kind keep ask s) f) (.comp (lookF kind) (listF [.prim "id", first, .const F]))

/-- An unreached request, and a lost one where the context says asking twice does what asking once does. -/
def againF (safe : Form) : Form :=
  .cond (eqF (.sel 3) (.const Kind.unreached.obj)) (.const T)
    (.cond (eqF (.sel 3) (.const Kind.lost.obj)) (.comp safe (.sel 1)) (.const F))

/-- An answered request whose answer does not hold what it should yet, where asking twice does what asking once does. -/
def rereadF (safe unfilled : Form) : Form :=
  .cond (eqF (.sel 3) (.const Kind.answered.obj)) (.cond (.comp safe (.sel 1)) unfilled (.const F)) (.const F)

/-! ## What the attempts come to -/

/-- The world a request meets: what the first attempt answers, what each further one answers after its pause, and what
became of an attempt. -/
structure World where
  first : Obj
  ask : Nat → Obj
  kind : Obj → Kind

/-- One step over the answers so far, the last first: another attempt where the step's test holds of the last. -/
def World.next (w : World) (as : List Obj) (s : (Obj → Bool) × Nat) : List Obj :=
  match as with
  | [] => []
  | a :: as => if s.1 a then w.ask s.2 :: a :: as else a :: as

/-- The answers of the attempts made, the last first. -/
def World.trail (w : World) (steps : List ((Obj → Bool) × Nat)) : List Obj := steps.foldl w.next [w.first]

/-- The state after the attempts as: the last answer, its kind, and whether any attempt may have arrived. -/
def World.state (w : World) (c : Obj) : List Obj → Option Obj
  | [] => none
  | a :: as => some (.q [c, a, (w.kind a).obj, tv ((a :: as).any fun a => (w.kind a).arrived)])

theorem evF_arrived (c a b : Obj) (k : Kind) : evF (arrivedF 4) (.q [c, a, b, k.obj]) = some (tv k.arrived) := by
  cases k <;> simp [arrivedF, evF, Kind.arrived, Kind.obj, Kind.text, prim, beq_atoms, tv, T, F]

theorem evF_look {w : World} {kind : Form} {c a : Obj} (o : Bool)
    (hk : evF kind (.q [c, a]) = some (w.kind a).obj) :
    evF (lookF kind) (.q [c, a, tv o]) = some (.q [c, a, (w.kind a).obj, tv ((w.kind a).arrived || o)]) := by
  have hp : evF (.pair (.sel 1) (.sel 2)) (.q [c, a, tv o]) = some (.q [c, a]) := by simp [evF]
  have h1 : evF (listF [.sel 1, .sel 2, .sel 3, .comp kind (.pair (.sel 1) (.sel 2))]) (.q [c, a, tv o]) =
      some (.q [c, a, tv o, (w.kind a).obj]) := by
    simp [evF_listF, evF_comp, hp, hk, evF_sel]
  rw [lookF, evF_comp, h1, Option.bind_some]
  have ht := evF_arrived c a (tv o) (w.kind a)
  have h4 : evF (.cond (arrivedF 4) (.const T) (.sel 3)) (.q [c, a, tv o, (w.kind a).obj]) =
      some (tv ((w.kind a).arrived || o)) := by
    cases hw : (w.kind a).arrived with
    | false => rw [hw] at ht; rw [evF_cond_F _ _ _ _ ht]; simp [evF_sel]
    | true => rw [hw] at ht; rw [evF_cond_T _ _ _ _ ht]; simp [evF_const, tv]
  simp only [evF_listF, List.mapM_cons, List.mapM_nil, h4, evF_sel]
  rfl

/-- The program's attempts are the world's: whatever forms ask, keep and test, where each answers as the world says, the
form leaves the state of the answers the world's trail holds. -/
theorem evF_tries {w : World} {kind keep first : Form} {ask : Nat → Form} {c : Obj}
    (hf : evF first c = some w.first) (ha : ∀ p, evF (ask p) c = some (w.ask p))
    (hk : ∀ a, evF kind (.q [c, a]) = some (w.kind a).obj)
    (hr : ∀ a o, (evF keep (.q [c, a, (w.kind a).obj, tv o])).isSome) :
    ∀ (steps : List (Form × (Obj → Bool) × Nat)),
      (∀ s ∈ steps, ∀ a o, evF s.1 (.q [c, a, (w.kind a).obj, tv o]) = some (tv (s.2.1 a))) →
      evF (triesF kind keep first ask (steps.map fun s => (s.1, s.2.2))) c = w.state c (w.trail (steps.map (·.2))) ∧
        w.trail (steps.map (·.2)) ≠ [] := by
  have start : evF (.comp (lookF kind) (listF [.prim "id", first, .const F])) c = w.state c [w.first] := by
    have h : evF (listF [.prim "id", first, .const F]) c = some (.q [c, w.first, tv false]) := by
      simp [evF_listF, evF_prim, prim_id, hf, evF_const, tv]
    rw [evF_comp, h, Option.bind_some, evF_look false (hk _)]
    simp [World.state]
  suffices H : ∀ (steps : List (Form × (Obj → Bool) × Nat)) (f : Form) (as : List Obj), as ≠ [] →
      evF f c = w.state c as →
      (∀ s ∈ steps, ∀ a o, evF s.1 (.q [c, a, (w.kind a).obj, tv o]) = some (tv (s.2.1 a))) →
      let bs := (steps.map (·.2)).foldl w.next as
      evF ((steps.map fun s => (s.1, s.2.2)).foldl (fun f s => .comp (stepF kind keep ask s) f) f) c = w.state c bs ∧
        bs ≠ [] from
    fun steps hs => H steps _ [w.first] (by simp) start hs
  intro steps
  induction steps with
  | nil => exact fun f as hn hf _ => ⟨hf, hn⟩
  | cons s ss ih =>
    intro f as hn hf hs
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hn
    simp only [List.map_cons, List.foldl_cons]
    refine ih _ _ (by rw [World.next]; split <;> simp) ?_ (fun t ht => hs t (List.mem_cons_of_mem _ ht))
    rw [evF_comp, hf, World.state, Option.bind_some, stepF]
    have hm := hs s List.mem_cons_self a ((a :: as).any fun a => (w.kind a).arrived)
    cases hb : s.2.1 a with
    | false =>
      rw [hb] at hm
      rw [evF_cond_F _ _ _ _ hm, evF_prim, prim_id]
      simp [World.state, World.next, hb]
    | true =>
      rw [hb] at hm
      rw [evF_cond_T _ _ _ _ hm, evF_comp]
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hr a ((a :: as).any fun a => (w.kind a).arrived))
      have h : evF (listF [.sel 1, .comp (.sel 2) (.pair keep (.comp (ask s.2.2) (.sel 1))), .sel 4])
          (.q [c, a, (w.kind a).obj, tv ((a :: as).any fun a => (w.kind a).arrived)]) =
          some (.q [c, w.ask s.2.2, tv ((a :: as).any fun a => (w.kind a).arrived)]) := by
        have hp : evF (.comp (.sel 2) (.pair keep (.comp (ask s.2.2) (.sel 1))))
            (.q [c, a, (w.kind a).obj, tv ((a :: as).any fun a => (w.kind a).arrived)]) = some (w.ask s.2.2) := by
          rw [evF_comp, evF_pair, hr, Option.bind_some, evF_comp, evF_sel]
          simp [ha, evF_sel]
        simp only [evF_listF, List.mapM_cons, List.mapM_nil, hp, evF_sel]
        rfl
      rw [h, Option.bind_some, evF_look _ (hk _)]
      simp [World.state, World.next, hb]

/-- A request costs at most one attempt more than there are pauses. -/
theorem trail_length (w : World) : ∀ steps : List ((Obj → Bool) × Nat), (w.trail steps).length ≤ steps.length + 1 := by
  suffices H : ∀ (steps : List ((Obj → Bool) × Nat)) (as : List Obj),
      (steps.foldl w.next as).length ≤ steps.length + as.length from
    fun steps => H steps [w.first]
  intro steps
  induction steps with
  | nil => simp
  | cons s ss ih =>
    intro as
    simp only [List.foldl_cons, List.length_cons]
    refine Nat.le_trans (ih _) ?_
    have : (w.next as s).length ≤ as.length + 1 := by
      cases as with
      | nil => simp [World.next]
      | cons a as => simp only [World.next]; split <;> simp
    omega

/-- Where every step asks again only after an attempt that did not arrive, at most the last attempt arrived: a call that
does more when made twice is never made twice. -/
theorem trail_once (w : World) : ∀ steps : List ((Obj → Bool) × Nat),
    (∀ s ∈ steps, ∀ a, s.1 a = true → (w.kind a).arrived = false) →
    ∀ a ∈ (w.trail steps).tail, (w.kind a).arrived = false := by
  suffices H : ∀ (steps : List ((Obj → Bool) × Nat)) (as : List Obj),
      (∀ a ∈ as.tail, (w.kind a).arrived = false) →
      (∀ s ∈ steps, ∀ a, s.1 a = true → (w.kind a).arrived = false) →
      ∀ a ∈ (steps.foldl w.next as).tail, (w.kind a).arrived = false from
    fun steps hs => H steps [w.first] (by simp) hs
  intro steps
  induction steps with
  | nil => exact fun _ h _ => h
  | cons s ss ih =>
    intro as h hs
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun t ht => hs t (List.mem_cons_of_mem _ ht))
    cases as with
    | nil => simp [World.next]
    | cons a as =>
      simp only [World.next]
      split
      · rename_i hb
        intro b hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hs s List.mem_cons_self _ hb
        · exact h b hm
      · exact h

/-- What againF asks: again after an unreached attempt, and after a lost one where that is safe. -/
def again (safe : Bool) (k : Kind) : Bool := k == .unreached || (k == .lost && safe)

theorem evF_again {safe : Form} {c a : Obj} {s : Bool} (h : evF safe c = some (tv s)) (k : Kind) (o : Bool) :
    evF (againF safe) (.q [c, a, k.obj, tv o]) = some (tv (again s k)) := by
  cases k <;> cases s <;>
    simp [againF, again, eqF, evF, h, Kind.obj, Kind.text, prim, beq_atoms, tv, T, F]

/-- What rereadF asks: again after an answer that does not hold what it should, where that is safe. -/
theorem evF_reread {safe unfilled : Form} {c a : Obj} {s u : Bool} (h : evF safe c = some (tv s)) (k : Kind) (o : Bool)
    (hu : evF unfilled (.q [c, a, k.obj, tv o]) = some (tv u)) :
    evF (rereadF safe unfilled) (.q [c, a, k.obj, tv o]) = some (tv (k == .answered && s && u)) := by
  have h3 : evF (.comp safe (.sel 1)) (.q [c, a, k.obj, tv o]) = some (tv s) := by simp [evF_comp, evF_sel, h]
  have ht : evF (eqF (.sel 3) (.const Kind.answered.obj)) (.q [c, a, k.obj, tv o]) = some (tv (k == .answered)) := by
    cases k <;> simp [eqF, evF, Kind.obj, Kind.text, prim, beq_atoms] <;> rfl
  cases hk : k == .answered with
  | false => rw [hk] at ht; rw [rereadF, evF_cond_F _ _ _ _ ht]; rfl
  | true =>
    rw [hk] at ht
    rw [rereadF, evF_cond_T _ _ _ _ ht]
    cases s with
    | false => rw [evF_cond_F _ _ _ _ h3]; rfl
    | true => rw [evF_cond_T _ _ _ _ h3, hu]; rfl

/-- A request the caller does not say is safe to repeat is asked again only after an attempt that did not arrive. -/
theorem again_unsafe (k : Kind) (h : again false k = true) : k.arrived = false := by
  cases k <;> simp_all [again, Kind.arrived]

/-- A REQUEST TRIED AGAIN. The emitted form's attempts are the world's, whatever asks, keeps and tests: after each of
the pauses ps where the attempt failed (againF), then after each of the pauses rs where its answer does not hold what it
should (rereadF). They are at most one more than the pauses; where asking twice may do more than asking once, at most one
of them arrived; and the state says that none arrived exactly where none did, which is where a call is still owed. -/
def Correct : Prop :=
  ∀ (w : World) (kind keep first safe unfilled : Form) (ask : Nat → Form) (c : Obj) (s : Bool) (u : Obj → Bool)
      (ps rs : List Nat),
    evF first c = some w.first → (∀ p, evF (ask p) c = some (w.ask p)) →
    (∀ a, evF kind (.q [c, a]) = some (w.kind a).obj) →
    (∀ a o, (evF keep (.q [c, a, (w.kind a).obj, tv o])).isSome) → evF safe c = some (tv s) →
    (∀ a o, evF unfilled (.q [c, a, (w.kind a).obj, tv o]) = some (tv (u a))) →
    ∃ a as, evF (triesF kind keep first ask
          ((ps.map fun p => (againF safe, p)) ++ rs.map fun p => (rereadF safe unfilled, p))) c =
        some (.q [c, a, (w.kind a).obj, tv ((a :: as).any fun a => (w.kind a).arrived)]) ∧
      (a :: as).length ≤ ps.length + rs.length + 1 ∧ (s = false → ∀ b ∈ as, (w.kind b).arrived = false)

theorem correct : Correct := by
  intro w kind keep first safe unfilled ask c s u ps rs hf ha hk hr hs hu
  let steps : List (Form × (Obj → Bool) × Nat) := (ps.map fun p => (againF safe, (fun a => again s (w.kind a)), p)) ++
    rs.map fun p => (rereadF safe unfilled, (fun a => w.kind a == .answered && s && u a), p)
  obtain ⟨h, hn⟩ := evF_tries hf ha hk hr steps (by
    intro t ht a o
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
      exact evF_again hs _ _
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
      exact evF_reread hs _ _ (hu a o))
  obtain ⟨a, as, he⟩ := List.exists_cons_of_ne_nil hn
  have hl := trail_length w (steps.map (·.2))
  have ho := trail_once w (steps.map (·.2))
  rw [he] at h hl ho
  refine ⟨a, as, ?_, by simpa [steps] using hl, ?_⟩
  · simpa [steps, Function.comp_def, World.state] using h
  · intro hs
    refine ho ?_
    intro t ht b hb
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    rcases List.mem_append.mp ht' with ht' | ht'
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht'
      exact again_unsafe _ (hs ▸ hb)
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht'
      simp [hs] at hb

end Core.Retry
