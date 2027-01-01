import LambdaHost.Core.Letters
/-
WHAT A RULE ASKS OF A TEXT AS IT IS WRITTEN. Whether one text holds another (text:contains), its lines and their words
(text:lines, text:words), and the tests of a letter's form that are made of them: whether it greets, signs, dashes, has a title,
or is marked up.
-/
namespace Core.Texts
open Mu Algebra
open Core.Decimals (run2 run3 run4 run5 both three four five single const when one two third nth Den_gt_i)
open Core.Numerals (ch chs Den_chs)
open Core.Letters (CaseDefs)
open Core.Theta (parts)

/-! ## Rows and columns -/

theorem prim_trans (n : Nat) (r : List V) (rs : List (List V)) (h : ∀ l ∈ r :: rs, l.length = n) :
    Mu.prim "trans" (.q ((r :: rs).map fun l => V.q l.toArray).toArray) =
      some (.ok (.q ((List.range n).map fun c => V.q ((r :: rs).map fun l => l[c]?.getD default).toArray).toArray)) := by
  have hr : r.length = n := h r (by simp)
  simp [Mu.prim, Mu.seq]
  rw [foldlM_push _ (fun c => V.q ((r :: rs).map fun l => l[c]?.getD default).toArray)]
  · show Except.ok _ = Except.ok _
    congr 2
    rw [Array.empty_append, hr, List.range_eq_range']
    rfl
  · intro c hc acc
    simp only [List.mem_range'_1, hr] at hc
    have row : ∀ (ls : List (List V)) (col : Array V), (∀ l ∈ ls, l.length = n) →
        (forIn (m := Except String) ls col fun a y =>
              if a.length ≤ c then
                (fun _ => ForInStep.yield (y.push (a[c]?.getD default))) <$>
                  (throw (toString "index " ++ c.repr ++ toString " out of " ++ a.length.repr) : Except String PUnit)
              else pure (ForInStep.yield (y.push (a[c]?.getD default)))) = Except.ok (col ++ (ls.map fun l => l[c]?.getD default).toArray) := by
      intro ls
      induction ls with
      | nil => intro col _; simp; rfl
      | cons l ls ih =>
        intro col hl
        have hlen := hl l (by simp)
        rw [List.forIn_cons, ite_eq_right (by omega)]
        refine (ih _ fun x hx => hl x (by simp [hx])).trans ?_
        simp
    rw [ite_eq_right (by omega)]
    refine (congrArg (Functor.map fun c => acc.push (V.q c)) (row rs #[r[c]?.getD default] fun l hl => h l (by simp [hl]))).trans ?_
    show Except.ok _ = Except.ok _
    simp

structure TextDefs (defs : Defs) : Prop extends CaseDefs defs where
  cut : Theta.TextDefs defs
  contains : defs["text:contains"]? = some L.«text:contains»
  within : defs["text:within"]? = some L.«text:within»
  worded : defs["text:words"]? = some L.«text:words»
  lined : defs["text:lines"]? = some L.«text:lines»
  stopped : defs["text:stop"]? = some L.«text:stop»
  marked_line : defs["text:marked_line"]? = some L.«text:marked_line»
  dashed : defs["text:dashed"]? = some L.«text:dashed»
  signs : defs["text:signed"]? = some L.«text:signed»
  marked : defs["text:marked"]? = some L.«text:marked»
  ascii : defs["text:ascii"]? = some L.«text:ascii»
  greeted : defs["text:greeted"]? = some L.«text:greeted»
  titled : defs["text:titled"]? = some L.«text:titled»
  or_all : defs["fp:or_all"]? = some L.«fp:or_all»

section
variable {defs : Defs} {reg : Reg} (hd : TextDefs defs)
include hd

theorem Den_trans (n : Nat) (r : List V) (rs : List (List V)) (h : ∀ l ∈ r :: rs, l.length = n) :
    Den defs reg (.s "trans") (.q ((r :: rs).map fun l => V.q l.toArray).toArray) =
      some (.q ((List.range n).map fun c => V.q ((r :: rs).map fun l => l[c]?.getD default).toArray).toArray) := by
  rw [eP hd.trans (by decide)]
  simp only [primOr, prim_trans n r rs h]; rfl

omit hd in
theorem chs_inj {a b : List Char} (h : chs a = chs b) : a = b := Theta.one_inj.mp h

theorem Den_amid (ds : List Char) (ls : List (List Char)) : Den defs reg (.s "theta:member") (.q #[chs ds, .q (ls.map chs).toArray]) = some (Mu.tv (ls.contains ds)) := by
  have o : ∀ l : List Char, (Obj.q (l.map fun c => .a (String.singleton c))).toV = chs l := fun l => by rw [toV_q, List.map_map]; rfl
  have := Den_member hd.toBaseDefs (reg := reg) (.q (ds.map fun c => .a (String.singleton c))) (ls.map fun l => .q (l.map fun c => .a (String.singleton c)))
  rw [toV_q, List.map_cons, List.map_cons, List.map_nil, o, toV_q, List.map_map, show (Obj.toV ∘ fun l : List Char => Obj.q (l.map fun c => .a (String.singleton c))) = chs from funext o, toV_tv] at this
  refine this.trans (congrArg (fun b => some (Mu.tv b)) ?_)
  rw [Bool.eq_iff_iff, List.any_map, List.any_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨l, hl, e⟩
    have e := (Core.DS.beq_iff _ _).mp e
    have : chs ds = chs l := by rw [← o, ← o, e]
    exact chs_inj this ▸ hl
  · intro h; exact ⟨ds, h, (Core.DS.beq_iff _ _).mpr rfl⟩

/-- Whether some characters stand one after another among others: whether they are one of the runs of their length. -/
def within (cs ds : List Char) : Bool :=
  decide (ds.length ≤ cs.length) && ((List.range (cs.length - ds.length + 1)).map fun c => (cs.drop c).take ds.length).contains ds

omit hd in
theorem within_iff (cs ds : List Char) : within cs ds = true ↔ ds <:+: cs := by
  unfold within
  rw [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨_, c, _, h⟩
    rw [← h]; exact ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix
  · rintro ⟨a, b, rfl⟩
    refine ⟨by simp; omega, a.length, by simp; omega, ?_⟩
    simp

theorem Den_within (cs ds : List Char) (hl : cs.length < 2 ^ 62) : Den defs reg (.s "text:within") (.q #[chs cs, chs ds]) = some (Mu.tv (within cs ds)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.within]
  have s1 := one (defs := defs) (reg := reg) (chs cs) [chs ds]
  have s2 := two (defs := defs) (reg := reg) (chs cs) (chs ds) []
  have n2 := run2 hD s2 (Den_null_v hd.toDedupDefs (ds.map ch))
  have l1 := run2 hD s1 (Den_length_v hd.toDedupDefs (cs.map ch))
  have l2 := run2 hD s2 (Den_length_v hd.toDedupDefs (ds.map ch))
  rw [List.isEmpty_map] at n2
  rw [List.length_map] at l1 l2
  refine when hD _ n2 (fun h => ?_) fun h => when hD _ (run2 hD (both hD l1 l2) (Den_lt_n hd.toDedupDefs _ _)) (fun g => ?_) fun g => ?_
  · obtain rfl : ds = [] := by simpa using h
    rw [show within cs [] = true from (within_iff cs []).mpr (List.nil_infix)]; exact const hD _ _
  · have g := of_decide_eq_true g
    rw [show within cs ds = false by unfold within; rw [decide_eq_false (by omega)]; rfl]; exact const hD _ _
  have g := of_decide_eq_false g
  have hm : 0 < ds.length := by cases ds with | nil => cases h | cons => simp
  have sub := run2 hD (both hD l1 l2) (Den_minus hd.toDedupDefs _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega))
  have wide := run2 hD (both hD sub (const hD (.n 1) _)) (Den_plus hd.toDedupDefs _ 1 (by simp only [MIN]; omega) (by simp only [MAX]; omega))
  rw [show (cs.length : Int) - ds.length + 1 = ((cs.length - ds.length + 1 : Nat) : Int) by omega] at wide
  generalize hn : cs.length - ds.length + 1 = n at wide
  have io := run3 hD s2 (by have := Den_length_v hd.toDedupDefs (reg := reg) (ds.map ch); rwa [List.length_map] at this) (Den_iota hd.toDedupDefs ds.length (by omega))
  have di := Den_distl_v hd.toDedupDefs (reg := reg) (.q #[chs cs, .n (n : Nat)]) (nums 1 ds.length)
  rw [nums, List.map_map] at di
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (lam% S(A("COMP"), A("theta:take"), S(A("CONS"), S(A("COMP"), A("theta:drop"), S(A("CONS"), S(A("COMP"), N(1), N(1)),
      S(A("COMP"), A("-"), S(A("CONS"), N(2), K(N(1)))))), S(A("COMP"), N(2), N(1)))))
    (fun i : Nat => V.q #[.q #[chs cs, .n (n : Nat)], .n ((1 + i : Nat) : Int)]) (fun i => V.q (((cs.drop i).take n).map ch).toArray) (List.range ds.length) fun i hi => by
      have hi := List.mem_range.mp hi
      have f := one (defs := defs) (reg := reg) (.q #[chs cs, .n (n : Nat)]) [.n ((1 + i : Nat) : Int)]
      have back := run2 hD (both hD (two (reg := reg) (.q #[chs cs, .n (n : Nat)]) (.n ((1 + i : Nat) : Int)) []) (const hD (.n 1) _)) (Den_minus hd.toDedupDefs _ 1 (by simp only [MIN]; omega) (by simp only [MAX]; omega))
      rw [show ((1 + i : Nat) : Int) - 1 = (i : Nat) by omega] at back
      have dr := Den_drop hd.toDedupDefs (reg := reg) (cs.map ch) i (by simp; omega) (by simp; omega)
      have tk := Den_take hd.onBase (reg := reg) ((cs.map ch).drop i) n (by simp; omega)
      rw [← List.map_drop, ← List.map_take] at tk
      rw [← List.map_drop] at dr
      exact run2 hD (both hD (run2 hD (both hD (run2 hD f (one _ [_])) back) dr) (run2 hD f (two _ _ []))) tk
  have tr : Den defs reg (.s "trans") (.q ((List.range ds.length).map fun i => V.q (((cs.drop i).take n).map ch).toArray).toArray) =
      some (.q (((List.range n).map fun c => (cs.drop c).take ds.length).map chs).toArray) := by
    obtain ⟨m, hm⟩ : ∃ m, ds.length = m + 1 := ⟨ds.length - 1, by omega⟩
    have t := Den_trans hd (reg := reg) n (((cs.drop 0).take n).map ch) ((List.range m).map fun i => ((cs.drop (i + 1)).take n).map ch) (by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · simp; omega
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
        have := List.mem_range.mp hi
        simp; omega)
    have rows : ((cs.drop 0).take n).map ch :: (List.range m).map (fun i => ((cs.drop (i + 1)).take n).map ch) = (List.range ds.length).map fun i => ((cs.drop i).take n).map ch := by
      rw [hm, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    rw [rows, List.map_map] at t
    refine t.trans (congrArg (fun l : List V => some (V.q l.toArray)) ?_)
    rw [List.map_map]
    refine List.map_congr_left fun c hc => ?_
    have hc := List.mem_range.mp hc
    refine congrArg (fun l : List V => V.q l.toArray) ?_
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp at h1 h2
      simp [hc, show i + c = c + i by omega, show c + i < cs.length by omega]
  have mem := Den_amid hd (reg := reg) ds ((List.range n).map fun c => (cs.drop c).take ds.length)
  have inner := run4 hD (both hD (both hD s1 wide) io) di al tr
  refine (run2 hD (both hD s2 inner) mem).trans ?_
  unfold within
  rw [decide_eq_true (by omega), Bool.true_and, hn]

/-- **text:contains: whether a text holds another.** -/
theorem Den_contains (s t : String) (hl : s.toList.length < 2 ^ 62) : Den defs reg (.s "text:contains") (.q #[.s s, .s t]) = some (Mu.tv (within s.toList t.toList)) := by
  rw [Den_def defs reg hd.contains]
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "chars") V.s (fun x => chs x.toList) [s, t] fun x _ => Den_chs hd.toNumDefs x
  exact run2 hd.toDecDefs al (Den_within hd _ _ hl)

/-! ## Lines and words -/

omit hd in
/-- The words of a line, in small letters: what stands between spaces. -/
def words (cs : List Char) : List (List Char) := ((parts ' ' cs).filter fun p => !p.isEmpty).map (List.map Char.toLower)

omit hd in
/-- The lines of a text that say something, each as its words. A return before a line's end is none of it. -/
def lines (cs : List Char) : List (List (List Char)) := ((parts '\n' (cs.filter fun c => !decide (c = '\r'))).map words).filter fun l => !l.isEmpty

omit hd in
/-- Words, as lambda/base holds them. -/
def wv (ws : List (List Char)) : V := .q (ws.map fun w => V.s (String.ofList w)).toArray

omit hd in
/-- Each of a sequence on its own where it passes a test, and nothing in the place of any other. -/
def sieve {α : Type} (e : α → V) (c : α → Bool) (l : List α) : V := .q (l.map fun a => V.q (if c a then [e a] else []).toArray).toArray

theorem Den_sieve {α : Type} (p : V) (e : α → V) (c : α → Bool) (l : List α) (h : ∀ a ∈ l, Den defs reg p (e a) = some (Mu.tv (c a))) :
    Den defs reg (.q #[.s "ALPHA", .q #[.s "COND", p, .q #[.s "CONS", .s "id"], .q #[.s "CONST", .q #[]]]]) (.q (l.map e).toArray) = some (sieve e c l) :=
  Theta.Den_each hd.toBaseDefs (reg := reg) (.q #[.s "COND", p, .q #[.s "CONS", .s "id"], .q #[.s "CONST", .q #[]]]) e
    (fun a => V.q (if c a then [e a] else []).toArray) l fun a ha => by
      have hD := hd.toDecDefs
      refine when hD _ (h a ha) (fun b => ?_) fun b => ?_
      · rw [ite_eq_left b]; exact single hD (eId hd.base _)
      · rw [ite_eq_right (by rw [b]; decide)]; exact const hD _ _

/-- And then those that pass it. -/
theorem Den_sifted {α : Type} (e : α → V) (c : α → Bool) (l : List α) : Den defs reg (.s "theta:flatten") (sieve e c l) = some (.q ((l.filter c).map e).toArray) := by
  have fl := Den_flatten hd.toBaseDefs (reg := reg) (l.map fun a => if c a then [e a] else [])
  rw [List.map_map] at fl
  refine fl.trans (congrArg (fun l : List V => some (V.q l.toArray)) ?_)
  clear fl
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.flatten_cons, ih]; by_cases b : c a <;> simp [b]

omit hd in
theorem veq_text (a b : List Char) : veq (.s (String.ofList a)) (.s (String.ofList b)) = decide (a = b) := by
  rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq]
  exact ⟨fun h => by have := congrArg String.toList (V.s.inj h); simpa using this, fun h => by rw [h]⟩

theorem Den_words (t : String) : Den defs reg (.s "text:words") (.s t) = some (wv (words t.toList)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.worded]
  have pc := Theta.Den_pieces hd.cut (reg := reg) ' ' t
  have sv := Den_sieve hd (reg := reg) (lam% S(A("COMP"), A("not"), S(A("COMP"), A("eq"), S(A("CONS"), A("id"), K(A(""))))))
    (fun p => V.s (String.ofList p)) (fun p => !p.isEmpty) (parts ' ' t.toList) fun p _ => by
      have q := run2 hD (both hD (eId hd.base _) (const hD (reg := reg) (.s "") (.s (String.ofList p)))) (Den_eq_v hd.toDedupDefs _ _)
      rw [show (V.s "") = .s (String.ofList []) from rfl, veq_text, show decide (p = []) = p.isEmpty by cases p <;> rfl] at q
      exact run2 hD q (Den_not_v hd.toDedupDefs _)
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "strdown") (fun p => V.s (String.ofList p)) (fun p => V.s (String.ofList (p.map Char.toLower)))
    ((parts ' ' t.toList).filter fun p => !p.isEmpty) fun p _ => by
      have := Letters.Den_lower hd.toCaseDefs (reg := reg) (String.ofList p)
      rwa [String.toList_ofList] at this
  have fin := run4 hD (run2 hD (both hD (const hD (ch ' ') _) (eId hd.base _)) pc) sv (Den_sifted hd _ _ _) al
  rw [show (((parts ' ' t.toList).filter fun p => !p.isEmpty).map fun p => V.s (String.ofList (p.map Char.toLower))) =
    (words t.toList).map fun w => V.s (String.ofList w) by rw [words, List.map_map]; rfl] at fin
  exact fin

/-- **text:lines: a text's lines, as words.** -/
theorem Den_lines (t : String) (hl : t.toList.length < 2 ^ 62) : Den defs reg (.s "text:lines") (.s t) = some (.q ((lines t.toList).map wv).toArray) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.lined]
  have noReturn : Den defs reg _ (.s t) = some (.s (String.ofList (t.toList.filter fun c => !decide (c = '\r')))) :=
    when hD _ (run2 hD (both hD (eId hd.base _) (const hD (ch '\r') _)) (Den_contains hd t _ hl))
      (fun _ => run2 hD (both hD (const hD _ _) (run2 hD (Den_chs hd.toNumDefs t)
        (run2 hD (Den_sieve hd (lam% S(A("COMP"), A("not"), S(A("COMP"), A("eq"), S(A("CONS"), A("id"), K(A("\r")))))) ch (fun c => !decide (c = '\r')) t.toList
          fun c _ => run2 hD (Letters.Den_is hd.toCaseDefs c '\r') (Den_not_v hd.toDedupDefs _)) (Den_sifted hd _ _ _)))) (Letters.Den_joined hd.toCaseDefs _))
      fun h => by
        rw [eId hd.base]
        have : '\r' ∉ t.toList := fun m => by
          have i : within t.toList (String.singleton '\r').toList = true := by
            rw [within_iff, Letters.single_list]
            obtain ⟨a, b, e⟩ := List.append_of_mem m
            exact ⟨a, b, by rw [e]; simp⟩
          rw [i] at h; cases h
        rw [List.filter_eq_self.mpr fun c hc => by simp; rintro rfl; exact this hc, String.ofList_toList]
  have pc := Theta.Den_pieces hd.cut (reg := reg) '\n' (String.ofList (t.toList.filter fun c => !decide (c = '\r')))
  rw [String.toList_ofList] at pc
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "text:words") (fun p => V.s (String.ofList p)) (fun p => wv (words p))
    (parts '\n' (t.toList.filter fun c => !decide (c = '\r'))) fun p _ => by
      have := Den_words hd (reg := reg) (String.ofList p)
      rwa [String.toList_ofList] at this
  rw [show ((parts '\n' (t.toList.filter fun c => !decide (c = '\r'))).map fun p => wv (words p)) = ((parts '\n' (t.toList.filter fun c => !decide (c = '\r'))).map words).map wv by
    rw [List.map_map]; rfl] at al
  have sv := Den_sieve hd (reg := reg) (.q #[.s "COMP", .s "not", .s "null"]) wv (fun l => !l.isEmpty) ((parts '\n' (t.toList.filter fun c => !decide (c = '\r'))).map words) fun l _ => by
    have n := Den_null_v hd.toDedupDefs (reg := reg) (l.map fun w => V.s (String.ofList w))
    rw [List.isEmpty_map] at n
    exact run2 hD n (Den_not_v hd.toDedupDefs _)
  exact run5 hD noReturn (both hD (const hD (ch '\n') _) (eId hd.base _)) pc al (run2 hD sv (Den_sifted hd _ _ _))

/-- Texts written one after another. -/
theorem Den_write (ls : List (List Char)) : Den defs reg (.s "implode") (.q #[.s "", wv ls]) = some (.s (String.ofList ls.flatten)) := by
  refine (Den_implode hd.toDedupDefs "" _ (by simp [isAtomV])).trans (congrArg (fun s => some (V.s s)) (String.toList_injective ?_))
  rw [String.toList_intercalate]
  show List.intercalate [] _ = _
  rw [Nested.intercalate_nil, String.toList_ofList, List.map_map, List.map_map]
  congr 1
  refine (List.map_congr_left fun c _ => ?_).trans (List.map_id _)
  simp [txt]

omit hd in
/-- The characters of ASCII. -/
def ASCII : List Char := (List.range 128).map Char.ofNat

theorem Den_ascii (x : V) : Den defs reg (.s "text:ascii") x = some (chs ASCII) := by
  rw [Den_def defs reg hd.ascii]
  exact const hd.toDecDefs (chs ASCII) x

/-- The character of a number, first of those from it on. -/
theorem Den_ascii_at (n : Nat) (h : n < 128) : Den defs reg (.s "theta:drop") (.q #[chs ASCII, .n n]) = some (.q (ch (Char.ofNat n) :: (ASCII.map ch).drop (n + 1)).toArray) := by
  have dr := Den_drop hd.toDedupDefs (reg := reg) (ASCII.map ch) n (by simp [ASCII]; omega) (by simp [ASCII])
  rw [List.drop_eq_getElem_cons (by simp [ASCII]; omega)] at dr
  simpa only [ASCII, List.getElem_map, List.getElem_range] using dr

/-! ## The form of a letter -/

theorem Den_ors (bs : List Bool) : Den defs reg (.s "fp:or_all") (.q (bs.map Mu.tv).toArray) = some (Mu.tv (bs.any id)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.or_all]
  have n := Den_null_v hd.toDedupDefs (reg := reg) (bs.map Mu.tv)
  rw [List.isEmpty_map] at n
  refine when hD _ n (fun h => ?_) fun h => ?_
  · obtain rfl : bs = [] := by simpa using h
    exact const hD _ _
  · refine (Den_insert defs reg hd.insert (.s "fp:or2") _).trans ?_
    clear n
    induction bs with
    | nil => cases h
    | cons b bs ih =>
      cases bs with
      | nil => simp [insL]
      | cons c bs =>
        rw [List.map_cons, List.map_cons, insL, ← List.map_cons, ih rfl, Option.bind_some]
        exact Numerals.Den_or2 hd.toNumDefs b _

/-- Whether a word is one of some. -/
def among (w : List Char) (ks : List String) : Bool := ks.any fun k => decide (k.toList = w)

theorem Den_among (w : List Char) (ks : List String) : Den defs reg (.s "theta:member") (.q #[.s (String.ofList w), .q (ks.map V.s).toArray]) = some (Mu.tv (among w ks)) := by
  have := Den_member hd.toBaseDefs (reg := reg) (.a (String.ofList w)) (ks.map .a)
  rw [toV_q, List.map_cons, List.map_cons, List.map_nil, toV_q, List.map_map, toV_tv] at this
  refine this.trans (congrArg (fun b => some (Mu.tv b)) ?_)
  unfold among
  rw [List.any_map]
  congr 1; funext k
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Function.comp_apply, Core.DS.beq_iff]
  exact ⟨fun h => by have := congrArg String.toList (Obj.a.inj h); simpa using this.symm, fun h => by rw [← h, String.ofList_toList]⟩

theorem Den_text_in (w : List Char) (ws : List (List Char)) :
    Den defs reg (.s "theta:member") (.q #[.s (String.ofList w), .q (ws.map fun w => V.s (String.ofList w)).toArray]) = some (Mu.tv (decide (w ∈ ws))) := by
  have := Den_among hd (reg := reg) w (ws.map String.ofList)
  rw [List.map_map] at this
  refine this.trans (congrArg (fun b => some (Mu.tv b)) ?_)
  rw [Bool.eq_iff_iff, decide_eq_true_eq, among, List.any_map, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, e⟩; have e := of_decide_eq_true e; rw [String.toList_ofList] at e; exact e ▸ hx
  · intro h; exact ⟨w, h, decide_eq_true (String.toList_ofList)⟩

omit hd in
/-- The last character of a line. -/
def stop (l : List (List Char)) : List Char := (l.getLast?.getD []).getLast?.toList

omit hd in
/-- What a line is: words, each of a character or more. -/
def Line (l : List (List Char)) : Prop := l ≠ [] ∧ ∀ w ∈ l, w ≠ []

omit hd in
theorem line_of {cs : List Char} {l : List (List Char)} (h : l ∈ lines cs) : Line l := by
  unfold lines at h
  obtain ⟨m, e⟩ := List.mem_filter.mp h
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp m
  refine ⟨by simpa using e, fun w hw => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
  have := (List.mem_filter.mp hq).2
  simpa using this

theorem Den_stop (l : List (List Char)) (h : Line l) : Den defs reg (.s "text:stop") (wv l) = some (.s (String.ofList (stop l))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.stopped]
  obtain ⟨h1, h2⟩ := h
  cases l with
  | nil => exact absurd rfl h1
  | cons w l =>
    have r := Den_1r hd.toDedupDefs (reg := reg) (V.s (String.ofList w)) (l.map fun w => V.s (String.ofList w))
    have e : (V.s (String.ofList w) :: l.map fun w => V.s (String.ofList w)).getLast (by simp) = V.s (String.ofList ((w :: l).getLast (by simp))) := by
      have := List.getLast_map (f := fun w => V.s (String.ofList w)) (l := w :: l) (by simp)
      exact this
    rw [e] at r
    have hw := h2 ((w :: l).getLast (by simp)) (List.getLast_mem _)
    have sd : (w :: l).getLast?.getD [] = (w :: l).getLast (by simp) := by rw [List.getLast?_eq_some_getLast (by simp)]; rfl
    unfold stop
    rw [sd]
    generalize (w :: l).getLast _ = z at *
    cases z with
    | nil => exact absurd rfl hw
    | cons x z =>
      have c := Den_chs hd.toNumDefs (reg := reg) (String.ofList (x :: z))
      rw [String.toList_ofList] at c
      have s := Den_1r hd.toDedupDefs (reg := reg) (ch x) (z.map ch)
      refine (run3 hD r c s).trans ?_
      have := List.getLast_map (f := ch) (l := x :: z) (by simp)
      rw [show (ch x :: z.map ch).getLast (by simp) = ch ((x :: z).getLast (by simp)) from this, List.getLast?_eq_some_getLast (by simp)]
      rfl

omit hd in
/-- Whether a line opens as Markdown does: with a mark, or with a number of one or two digits and a stop. -/
def markedLine (l : List (List Char)) : Bool :=
  let w := l.head?.getD []
  among w ["#", "##", "###", "-", "*", "•", ">"] || (w.head?.any Char.isDigit && (decide (w.getLast? = some '.') && !decide (3 < w.length)))

/-- A test of two parts, the second asked where the first fails. -/
theorem orElse {f g x : V} {a b : Bool} (ha : Den defs reg f x = some (Mu.tv a)) (hb : a = false → Den defs reg g x = some (Mu.tv b)) :
    Den defs reg (.q #[.s "COND", f, .q #[.s "CONST", .s "T"], g]) x = some (Mu.tv (a || b)) := by
  refine when hd.toDecDefs a ha (fun h => ?_) fun h => ?_
  · rw [h]; exact const hd.toDecDefs _ _
  · rw [hb h, h]; rfl
theorem andThen {f g x : V} {a b : Bool} (ha : Den defs reg f x = some (Mu.tv a)) (hb : a = true → Den defs reg g x = some (Mu.tv b)) :
    Den defs reg (.q #[.s "COND", f, g, .q #[.s "CONST", .s "F"]]) x = some (Mu.tv (a && b)) := by
  refine when hd.toDecDefs a ha (fun h => ?_) fun h => ?_
  · rw [hb h, h]; rfl
  · rw [h]; exact const hd.toDecDefs _ _

/-- Whether a sequence has no more than some elements. -/
theorem Den_few (l : List V) (k : Nat) :
    Den defs reg (.q #[.s "COMP", .s "not", .q #[.s "COMP", .s "gt", .q #[.s "CONS", .s "length", .q #[.s "CONST", .n k]]]]) (.q l.toArray) = some (Mu.tv !decide (k < l.length)) := by
  have hD := hd.toDecDefs
  have := run2 hD (run2 hD (both hD (Den_length_v hd.toDedupDefs (reg := reg) l) (const hD (.n k) _)) (Den_gt_i hD _ _)) (Den_not_v hd.toDedupDefs _)
  rwa [show decide ((k : Int) < (l.length : Nat)) = decide (k < l.length) from decide_eq_decide.mpr (by omega)] at this

omit hd in
theorem Den_first (w : List Char) (l : List (List Char)) : Den defs reg (.n 1) (wv (w :: l)) = some (.s (String.ofList w)) := one _ _

theorem Den_markedline (l : List (List Char)) (h : Line l) : Den defs reg (.s "text:marked_line") (wv l) = some (Mu.tv (markedLine l)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.marked_line]
  obtain ⟨h1, h2⟩ := h
  cases l with
  | nil => exact absurd rfl h1
  | cons w l =>
    have hw := h2 w (by simp)
    unfold markedLine
    simp only [List.head?_cons, Option.getD_some]
    refine orElse hd (run2 hD (both hD (Den_first w l) (const hD _ _)) (Den_among hd w ["#", "##", "###", "-", "*", "•", ">"])) fun _ => ?_
    cases w with
    | nil => exact absurd rfl hw
    | cons x w =>
      have c := Den_chs hd.toNumDefs (reg := reg) (String.ofList (x :: w))
      rw [String.toList_ofList] at c
      have lastly : Den defs reg (.s "1r") (chs (x :: w)) = some (ch ((x :: w).getLast (by simp))) := by
        refine (Den_1r hd.toDedupDefs (reg := reg) (ch x) (w.map ch)).trans ?_
        exact congrArg some (List.getLast_map (f := ch) (l := x :: w) (by simp))
      have eq := run2 hD (both hD lastly (const hD (ch '.') _)) (Den_eq_v hd.toDedupDefs _ _)
      rw [show veq (ch ((x :: w).getLast (by simp))) (ch '.') = decide ((x :: w).getLast? = some '.') by
        rw [List.getLast?_eq_some_getLast (by simp)]; exact (Numerals.veq_ch _ _).trans (decide_eq_decide.mpr (by simp))] at eq
      have few := Den_few hd (reg := reg) ((x :: w).map ch) 3
      rw [List.length_map] at few
      exact run3 hD (Den_first (x :: w) l) c (andThen hd (run2 hD (one (ch x) (w.map ch)) (Numerals.Den_isdigit hd.toNumDefs x)) fun _ => andThen hd eq fun _ => few)

omit hd in
/-- Whether a text dashes: with an em dash, an en dash, or a hyphen between two spaces. -/
def dashed (cs : List Char) : Bool := within cs "—".toList || (within cs "–".toList || within cs " - ".toList)

theorem Den_dashed (t : String) (hl : t.toList.length < 2 ^ 62) : Den defs reg (.s "text:dashed") (.s t) = some (Mu.tv (dashed t.toList)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.dashed]
  have has := fun u => run2 hD (both hD (eId hd.base _) (const hD (reg := reg) (.s u) (.s t))) (Den_contains hd t u hl)
  exact orElse hd (has _) fun _ => orElse hd (has _) fun _ => has _

omit hd in
/-- Whether a text holds Markdown: bold or code anywhere, or a line that opens so. -/
def marked (cs : List Char) : Bool := within cs "**".toList || (within cs "`".toList || (lines cs).any markedLine)

theorem Den_marked (t : String) (hl : t.toList.length < 2 ^ 62) : Den defs reg (.s "text:marked") (.s t) = some (Mu.tv (marked t.toList)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.marked]
  have has := fun u => run2 hD (both hD (eId hd.base _) (const hD (reg := reg) (.s u) (.s t))) (Den_contains hd t u hl)
  refine orElse hd (has _) fun _ => orElse hd (has _) fun _ => run2 hD (Den_lines hd t hl) ?_
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "text:marked_line") wv (fun l => Mu.tv (markedLine l)) (lines t.toList) fun l m => Den_markedline hd l (line_of m)
  have any := Den_ors hd (reg := reg) ((lines t.toList).map markedLine)
  rw [List.map_map] at any
  have n := Den_null_v hd.toDedupDefs (reg := reg) ((lines t.toList).map wv)
  rw [List.isEmpty_map] at n
  refine when hD _ n (fun e => ?_) fun _ => ?_
  · rw [show lines t.toList = [] by simpa using e]; exact const hD _ _
  · refine (run2 hD al any).trans ?_
    rw [List.any_map]; rfl

omit hd in
/-- **Whether a text ends as a letter does**, signed or with a closing: its last line has four words or fewer, is no question, and ends in no stop
or has two words or fewer. -/
def signed (cs : List Char) : Bool :=
  let l := (lines cs).getLast?.getD []
  !(lines cs).isEmpty && (!decide (4 < l.length) && (!decide (stop l = "?".toList) && (!among (stop l) [".", "?", "!"] || !decide (2 < l.length))))

theorem Den_signed (t : String) (hl : t.toList.length < 2 ^ 62) : Den defs reg (.s "text:signed") (.s t) = some (Mu.tv (signed t.toList)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.signs]
  have ln := Den_lines hd (reg := reg) t hl
  have n := Den_null_v hd.toDedupDefs (reg := reg) ((lines t.toList).map wv)
  rw [List.isEmpty_map] at n
  have all : ∀ l ∈ lines t.toList, Line l := fun l m => line_of m
  unfold signed
  simp only
  generalize lines t.toList = ls at *
  refine when hD _ (run2 hD ln n) (fun h => by rw [h]; exact const hD _ _) fun h => ?_
  rw [h, Bool.not_false, Bool.true_and]
  cases ls with
  | nil => cases h
  | cons l ls =>
    have r : Den defs reg (.s "1r") (.q ((l :: ls).map wv).toArray) = some (wv ((l :: ls).getLast (by simp))) :=
      (Den_1r hd.toDedupDefs (reg := reg) (wv l) (ls.map wv)).trans (congrArg some (List.getLast_map (f := wv) (l := l :: ls) (by simp)))
    have hz := all ((l :: ls).getLast (by simp)) (List.getLast_mem _)
    rw [List.getLast?_eq_some_getLast (by simp), Option.getD_some]
    generalize (l :: ls).getLast _ = z at *
    have few := fun k => Den_few hd (reg := reg) (z.map fun w => V.s (String.ofList w)) k
    simp only [List.length_map] at few
    have st := Den_stop hd (reg := reg) z hz
    have q := run2 hD (run2 hD (both hD st (const hD (.s "?") _)) (Den_eq_v hd.toDedupDefs _ _)) (Den_not_v hd.toDedupDefs _)
    rw [show (V.s "?") = .s (String.ofList "?".toList) from rfl, veq_text] at q
    have m := run2 hD (run2 hD (both hD st (const hD _ _)) (Den_among hd (stop z) [".", "?", "!"])) (Den_not_v hd.toDedupDefs _)
    exact run3 hD ln r (andThen hd (few 4) fun _ => andThen hd q fun _ => orElse hd m fun _ => few 2)

omit hd in
/-- **Whether a text greets**: its first line, a subject line set aside, has four words or fewer and opens with a greeting, and more comes after it. -/
def greeted (cs : List Char) : Bool :=
  let ls := (lines cs).filter fun l => !decide (l.head?.getD [] = "subject:".toList)
  let l := ls.head?.getD []
  decide (1 < ls.length) && (among (l.head?.getD []) ["hi", "hi,", "hi!", "hello", "hello,", "hello!", "hey", "hey,", "dear", "greetings", "greetings,"] && !decide (4 < l.length))

/-- Whether a line opens with a word. -/
theorem Den_opens (l : List (List Char)) (h : Line l) (w : List Char) :
    Den defs reg (.q #[.s "COMP", .s "eq", .q #[.s "CONS", .n 1, .q #[.s "CONST", .s (String.ofList w)]]]) (wv l) = some (Mu.tv (decide (l.head?.getD [] = w))) := by
  have hD := hd.toDecDefs
  cases l with
  | nil => exact absurd rfl h.1
  | cons x l =>
    have q := run2 hD (both hD (Den_first (defs := defs) (reg := reg) x l) (const hD (.s (String.ofList w)) _)) (Den_eq_v hd.toDedupDefs _ _)
    rw [veq_text] at q
    exact q

theorem Den_greeted (t : String) (hl : t.toList.length < 2 ^ 62) : Den defs reg (.s "text:greeted") (.s t) = some (Mu.tv (greeted t.toList)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.greeted]
  have ln := Den_lines hd (reg := reg) t hl
  have all : ∀ l ∈ lines t.toList, Line l := fun l m => line_of m
  have sv := Den_sieve hd (reg := reg) (.q #[.s "COMP", .s "not", .q #[.s "COMP", .s "eq", .q #[.s "CONS", .n 1, .q #[.s "CONST", .s (String.ofList "subject:".toList)]]]]) wv
    (fun l => !decide (l.head?.getD [] = "subject:".toList)) (lines t.toList) fun l m => run2 hD (Den_opens hd l (all l m) _) (Den_not_v hd.toDedupDefs _)
  refine run3 hD ln (run2 hD sv (Den_sifted hd _ _ _)) ?_
  unfold greeted
  simp only
  have all2 : ∀ l ∈ (lines t.toList).filter fun l => !decide (l.head?.getD [] = "subject:".toList), Line l := fun l m => all l (List.mem_filter.mp m).1
  generalize ((lines t.toList).filter fun l => !decide (l.head?.getD [] = "subject:".toList)) = ls at *
  have len := Den_length_v hd.toDedupDefs (reg := reg) (ls.map wv)
  rw [List.length_map] at len
  have g := run2 hD (both hD len (const hD (.n 1) _)) (Den_gt_i hD _ _)
  rw [show decide ((1 : Int) < (ls.length : Nat)) = decide (1 < ls.length) from decide_eq_decide.mpr (by omega)] at g
  refine andThen hd g fun e => ?_
  cases ls with
  | nil => cases e
  | cons l ls =>
    have hz := all2 l (by simp)
    refine run2 hD (one (wv l) (ls.map wv)) ?_
    rw [List.head?_cons, Option.getD_some]
    cases l with
    | nil => exact absurd rfl hz.1
    | cons w l =>
      have few := Den_few hd (reg := reg) ((w :: l).map fun w => V.s (String.ofList w)) 4
      rw [List.length_map] at few
      exact andThen hd (run2 hD (both hD (Den_first w l) (const hD _ _)) (Den_among hd w ["hi", "hi,", "hi!", "hello", "hello,", "hello!", "hey", "hey,", "dear", "greetings", "greetings,"])) fun _ => few

omit hd in
/-- **Whether a text has a title**: a subject line, or between its first line and its last one of six words or fewer with no stop and no Markdown. -/
def titled (cs : List Char) : Bool :=
  (lines cs).any (fun l => decide (l.head?.getD [] = "subject:".toList)) || (decide (2 < (lines cs).length) &&
    (lines cs).dropLast.tail.any fun l => !decide (6 < l.length) && (!among (stop l) [".", "?", "!", ",", ";", ":"] && !markedLine l))

theorem Den_titled (t : String) (hl : t.toList.length < 2 ^ 62) : Den defs reg (.s "text:titled") (.s t) = some (Mu.tv (titled t.toList)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.titled]
  refine run2 hD (Den_lines hd t hl) ?_
  have all : ∀ l ∈ lines t.toList, Line l := fun l m => line_of m
  unfold titled
  generalize lines t.toList = ls at *
  have n := Den_null_v hd.toDedupDefs (reg := reg) (ls.map wv)
  rw [List.isEmpty_map] at n
  have some_ : ∀ (f : V) (c : List (List Char) → Bool) (ls : List (List (List Char))), (∀ l ∈ ls, Den defs reg f (wv l) = some (Mu.tv (c l))) →
      Den defs reg (.q #[.s "COMP", .s "fp:or_all", .q #[.s "ALPHA", f]]) (.q (ls.map wv).toArray) = some (Mu.tv (ls.any c)) := fun f c ls h => by
    have al := Theta.Den_each hd.toBaseDefs (reg := reg) f wv (fun l => Mu.tv (c l)) ls h
    have any := Den_ors hd (reg := reg) (ls.map c)
    rw [List.map_map] at any
    refine (run2 hD al any).trans ?_
    rw [List.any_map]; rfl
  refine when hD _ n (fun e => ?_) fun e => ?_
  · obtain rfl : ls = [] := by simpa using e
    exact const hD _ _
  refine orElse hd (some_ _ _ ls fun l m => Den_opens hd l (all l m) "subject:".toList) fun _ => ?_
  have len := Den_length_v hd.toDedupDefs (reg := reg) (ls.map wv)
  rw [List.length_map] at len
  have g := run2 hD (both hD len (const hD (.n 2) _)) (Den_gt_i hD _ _)
  rw [show decide ((2 : Int) < (ls.length : Nat)) = decide (2 < ls.length) from decide_eq_decide.mpr (by omega)] at g
  refine andThen hd g fun e => ?_
  have e := of_decide_eq_true e
  cases ls with
  | nil => simp at e
  | cons l ls =>
    have s := Den_tlr_v hd.toDedupDefs (reg := reg) (wv l) (ls.map wv)
    rw [← List.map_cons, ← List.map_dropLast] at s
    have hd1 : (l :: ls).dropLast = l :: ls.dropLast := by cases ls with | nil => simp at e | cons => rfl
    rw [hd1] at s ⊢
    have tl := Den_tl_v hd.toDedupDefs (reg := reg) (wv l) (ls.dropLast.map wv)
    refine run3 hD s tl (some_ _ _ ls.dropLast fun l m => ?_)
    have hz := all l (List.mem_cons_of_mem _ ((List.dropLast_sublist ls).subset m))
    have few := Den_few hd (reg := reg) (l.map fun w => V.s (String.ofList w)) 6
    rw [List.length_map] at few
    have m := run2 hD (run2 hD (both hD (Den_stop hd (reg := reg) l hz) (const hD _ _)) (Den_among hd (stop l) [".", "?", "!", ",", ";", ":"])) (Den_not_v hd.toDedupDefs _)
    exact andThen hd few fun _ => andThen hd m fun _ => run2 hD (Den_markedline hd l hz) (Den_not_v hd.toDedupDefs _)

end

section
variable {defs : Defs} {reg : Reg} (hd : TextDefs defs)
include hd

omit hd in
/-- What is left of a path's place, as {3}, without its brackets. -/
def unbraced (c : Char) : Bool := !(c == '{' || c == '}')

/-- cn:atoi: the whole number that a text spells, in the brackets of a path's place or without them. -/
theorem Den_atoi (ha : defs["cn:atoi"]? = some L.«cn:atoi») (t : String) (h : ∀ c ∈ t.toList.filter unbraced, c.isDigit = true)
    (hm : Join.digitsVal (t.toList.filter unbraced) < 2 ^ 63) :
    Den defs reg (.s "cn:atoi") (.s t) = some (.n (Join.digitsVal (t.toList.filter unbraced) : Nat)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg ha]
  have each := Theta.Den_each hd.toBaseDefs (reg := reg) (.q #[.s "COND", .q #[.s "COMP", .s "eq", .q #[.s "CONS", .s "id", .q #[.s "CONST", ch '{']]], .q #[.s "CONST", .q #[]],
      .q #[.s "COND", .q #[.s "COMP", .s "eq", .q #[.s "CONS", .s "id", .q #[.s "CONST", ch '}']]], .q #[.s "CONST", .q #[]], .q #[.s "CONS", .s "id"]]]) ch
    (fun c => V.q (if unbraced c then [ch c] else []).toArray) t.toList fun c _ => by
      refine when hD _ (Letters.Den_is hd.toCaseDefs c '{') (fun b => ?_) fun b => when hD _ (Letters.Den_is hd.toCaseDefs c '}') (fun b' => ?_) fun b' => ?_
      · rw [of_decide_eq_true b]; exact const hD _ _
      · rw [of_decide_eq_true b']; exact const hD _ _
      · have : unbraced c = true := by simp [unbraced, of_decide_eq_false b, of_decide_eq_false b']
        rw [this]; exact single hD (eId hd.base _)
  exact run2 hD (run3 hD (Numerals.Den_chs hd.toNumDefs t) each (Den_sifted hd ch unbraced t.toList)) (Numerals.Den_int hd.toNumDefs _ h hm)

end
end Core.Texts
