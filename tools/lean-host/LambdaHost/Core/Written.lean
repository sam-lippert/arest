import LambdaHost.Core.Share
import LambdaHost.Text
/-
THE DEFINITIONS WRITTEN MEAN THE DEFINITIONS SAID. The census is given an app's definitions as the values the theorems
are about, and writes them so that each form they share, and each form too long for one definition, is a definition of
its own that the others call by name (Core.Share: rows). Backus's names stand for what DEFS holds of them (13.3.2), so a
name put where a form stood means what the form means. shareV_means proves that of each form the writer names, whatever
its counts say, and rows_mean of the whole: under any table that holds the definitions written, and leaves the mu's
forms and lambda's CONS and CONST as lambda/base has them, each definition said, called by its name, means the value
said.

table is the table a host has once it has read a text: each DEF read puts its definition, a later one in the place of an
earlier. served_means puts the three together with Text.read_written: the text the census prints is read as the
definitions written, and over the table that makes on lambda/base each name an app is served under means the value the
theorems are about. The compile decides what this asks (servable): that no name is written twice and that every number
is one of the mu's.
-/
namespace Core
open Mu Algebra

/-! ## Two values veq calls equal are one -/

mutual
theorem eq_of_veq : ∀ a b : V, veq a b = true → a = b
  | .s a, .s b, h => by rw [veq, beq_iff_eq] at h; rw [h]
  | .n a, .n b, h => by rw [veq, beq_iff_eq] at h; rw [h]
  | .q ⟨a⟩, .q ⟨b⟩, h => by rw [veq] at h; rw [eq_of_veqL a b h]
  | .s _, .n _, h => by simp [veq] at h
  | .s _, .q _, h => by simp [veq] at h
  | .n _, .s _, h => by simp [veq] at h
  | .n _, .q _, h => by simp [veq] at h
  | .q _, .s _, h => by simp [veq] at h
  | .q _, .n _, h => by simp [veq] at h
theorem eq_of_veqL : ∀ a b : List V, veqL a b = true → a = b
  | [], [], _ => rfl
  | u :: us, w :: ws, h => by
    rw [veqL, Bool.and_eq_true] at h
    rw [eq_of_veq u w h.1, eq_of_veqL us ws h.2]
  | [], _ :: _, h => by simp [veqL] at h
  | _ :: _, [], h => by simp [veqL] at h
end

/-! ## The writer's names -/

/-- A table that holds each of some definitions. -/
def HoldsAll (defs : Defs) (ds : List (String × V)) : Prop := ∀ p ∈ ds, defs[p.1]? = some p.2

/-- A table under which the mu's forms and lambda's CONS and CONST are as lambda/base has them. -/
structure Plain (defs : Defs) : Prop extends Base defs where
  insert : defs["INSERT"]? = none
  while_ : defs["WHILE"]? = none
  apndl : defs["apndl"]? = none

/-- The forms the writer finds by their hash are definitions it has written. -/
def Sharing.Inv (st : Sharing) : Prop := ∀ h, ∀ p ∈ st.named.getD h [], p ∈ st.defs.toList

theorem holds_of_prefix {defs : Defs} {st st' : Sharing} (h : ∃ l, st'.defs.toList = st.defs.toList ++ l)
    (hd : HoldsAll defs st'.defs.toList) : HoldsAll defs st.defs.toList := by
  obtain ⟨l, hl⟩ := h
  exact fun p hp => hd p (by rw [hl]; exact List.mem_append_left _ hp)

theorem nameV_means (th : Nat) (fpos : Bool) (st : Sharing) (body : V) (h : UInt64) (n left : Nat) (hI : st.Inv) :
    (nameV th fpos st body h n left).1.Inv ∧
    (∃ l, (nameV th fpos st body h n left).1.defs.toList = st.defs.toList ++ l) ∧
    ∀ (defs : Defs) (reg : Reg), HoldsAll defs (nameV th fpos st body h n left).1.defs.toList →
      Den defs reg (nameV th fpos st body h n left).2.1 = Den defs reg body := by
  unfold nameV
  split
  · split
    · rename_i p hp
      refine ⟨hI, ⟨[], by simp⟩, fun defs reg hd => ?_⟩
      have hm := List.mem_of_find?_eq_some hp
      have hv : p.2 = body := eq_of_veq _ _ (by have := List.find?_some hp; exact this)
      rw [Den_def defs reg (hd p (hI h p hm)), hv]
    · refine ⟨?_, ⟨[_], by simp; rfl⟩, fun defs reg hd => ?_⟩
      · intro h' p hp
        simp only [Std.HashMap.getD_insert] at hp
        simp only [Array.toList_push, List.mem_append, List.mem_singleton]
        split at hp
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact .inr rfl
          · exact .inl (hI _ p hp)
        · exact .inl (hI _ p hp)
      · exact Den_def defs reg (hd (_, body) (by simp))
  · exact ⟨hI, ⟨[], by simp⟩, fun _ _ _ => rfl⟩

theorem prefix_trans {a b c : List (String × V)} (h : ∃ l, b = a ++ l) (h' : ∃ l, c = b ++ l) : ∃ l, c = a ++ l := by
  obtain ⟨l, rfl⟩ := h
  obtain ⟨l', rfl⟩ := h'
  exact ⟨l ++ l', by simp⟩

mutual
/-- THE NAMED FORM MEANS THE FORM: under every table that holds the definitions the writer has written by then. -/
theorem shareV_means (th : Nat) : ∀ (v : V) (fpos : Bool) (st : Sharing), st.Inv →
    (shareV th fpos st v).1.Inv ∧ (∃ l, (shareV th fpos st v).1.defs.toList = st.defs.toList ++ l) ∧
    ∀ (defs : Defs) (reg : Reg), Plain defs → HoldsAll defs (shareV th fpos st v).1.defs.toList →
      Den defs reg (shareV th fpos st v).2.1 = Den defs reg v
  | .s _, _, st, hI => by
    rw [shareV]
    · exact ⟨hI, ⟨[], by simp⟩, fun _ _ _ _ => rfl⟩
    · exact nofun
  | .n _, _, st, hI => by
    rw [shareV]
    · exact ⟨hI, ⟨[], by simp⟩, fun _ _ _ _ => rfl⟩
    · exact nofun
  | .q ⟨xs⟩, fpos, st, hI => by
    rw [shareV]
    split
    · rename_i hq
      obtain ⟨h1, h2, h3⟩ := shareL_means th xs st 17 1 1 hI
      obtain ⟨g1, g2, g3⟩ := nameV_means th fpos (shareL th st xs 17 1 1).1 (.q ⟨(shareL th st xs 17 1 1).2.1⟩)
        (shareL th st xs 17 1 1).2.2.1 (shareL th st xs 17 1 1).2.2.2.1 (shareL th st xs 17 1 1).2.2.2.2 h1
      refine ⟨g1, prefix_trans h2 g2, fun defs reg hp hd => ?_⟩
      rw [g3 defs reg hd]
      have hh := h3 defs reg hp (holds_of_prefix g2 hd)
      match xs, hq, hh with
      | .s h :: as, hq, hh =>
        have hs : ∃ bs, (shareL th st (.s h :: as) 17 1 1).2.1 = .s h :: bs := by
          rw [shareL, shareV]; exact ⟨_, rfl⟩
          all_goals simp
        obtain ⟨bs, hbs⟩ := hs
        rw [hbs, List.map_cons, List.map_cons, List.cons.injEq] at hh
        rw [hbs]
        exact (Den_args defs reg hp.toBase hp.insert hp.while_ hq hh.2.symm).symm
      | [], hq, _ => simp [overForm] at hq
      | .n _ :: _, hq, _ => simp [overForm] at hq
      | .q _ :: _, hq, _ => simp [overForm] at hq
    · obtain ⟨g1, g2, g3⟩ := nameV_means th fpos st (.q ⟨xs⟩) (hashV (.q ⟨xs⟩)).1 (hashV (.q ⟨xs⟩)).2
        (hashV (.q ⟨xs⟩)).2 hI
      exact ⟨g1, g2, fun defs reg _ hd => g3 defs reg hd⟩
theorem shareL_means (th : Nat) : ∀ (xs : List V) (st : Sharing) (h : UInt64) (n l : Nat), st.Inv →
    (shareL th st xs h n l).1.Inv ∧ (∃ k, (shareL th st xs h n l).1.defs.toList = st.defs.toList ++ k) ∧
    ∀ (defs : Defs) (reg : Reg), Plain defs → HoldsAll defs (shareL th st xs h n l).1.defs.toList →
      (shareL th st xs h n l).2.1.map (Den defs reg) = xs.map (Den defs reg)
  | [], st, _, _, _, hI => by rw [shareL]; exact ⟨hI, ⟨[], by simp⟩, fun _ _ _ _ => rfl⟩
  | x :: xs, st, h, n, l, hI => by
    rw [shareL]
    obtain ⟨h1, h2, h3⟩ := shareV_means th x true st hI
    obtain ⟨g1, g2, g3⟩ := shareL_means th xs (shareV th true st x).1 (mixHash h (shareV th true st x).2.2.1)
      (n + (shareV th true st x).2.2.2.1) (l + (shareV th true st x).2.2.2.2) h1
    refine ⟨g1, prefix_trans h2 g2, fun defs reg hp hd => ?_⟩
    simp only [List.map_cons]
    rw [g3 defs reg hp hd, h3 defs reg hp (holds_of_prefix g2 hd)]
end

/-- Each definition given to the writer means, by its name, the value given, under a table that holds what it writes. -/
theorem rowsFrom_mean (th : Nat) : ∀ (ds : List (String × V)) (st : Sharing), st.Inv → ∀ (defs : Defs) (reg : Reg),
    Plain defs → HoldsAll defs (st.defs.toList ++ rowsFrom th st ds) →
      ∀ p ∈ ds, Den defs reg (.s p.1) = Den defs reg p.2
  | [], _, _, _, _, _, _, p, hp => by simp at hp
  | (name, v) :: ds, st, hI, defs, reg, hpl, hd, p, hp => by
    rw [rowsFrom] at hd
    obtain ⟨h1, ⟨l, hl⟩, h3⟩ := shareV_means th v false st hI
    have hx : ((shareV th false st v).1.defs.extract st.defs.size (shareV th false st v).1.defs.size).toList = l := by
      have hs : (shareV th false st v).1.defs.size = st.defs.size + l.length := by
        simpa using congrArg List.length hl
      rw [Array.toList_extract, hl, hs, List.extract_eq_drop_take]
      simp
    simp only [hx] at hd
    have hall : HoldsAll defs (shareV th false st v).1.defs.toList := fun q hq => hd q (by
      rw [hl] at hq
      simp only [List.mem_append, List.mem_cons] at hq ⊢
      rcases hq with hq | hq
      · exact .inl hq
      · exact .inr (.inl hq))
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [Den_def defs reg (hd (name, (shareV th false st v).2.1) (by simp)), h3 defs reg hpl hall]
    · refine rowsFrom_mean th ds (shareV th false st v).1 h1 defs reg hpl (fun q hq => hd q ?_) p hp
      rw [hl] at hq
      simp only [List.mem_append, List.mem_cons] at hq ⊢
      rcases hq with (hq | hq) | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inr hq))

/-- THE DEFINITIONS WRITTEN MEAN THE DEFINITIONS SAID: under a table that holds each of them, whatever the sharing's
thresholds are and however often two forms' hashes agree. -/
theorem rows_mean (th cut : Nat) (said : List (String × V)) (defs : Defs) (reg : Reg) (hp : Plain defs)
    (hd : HoldsAll defs (rows th cut said)) : ∀ p ∈ said, Den defs reg (.s p.1) = Den defs reg p.2 := by
  intro p hm
  have he := Den_listed defs reg hp.toBase hp.insert hp.while_ hp.apndl 1000000 p.2
  rw [rows, listedIn_all] at hd
  generalize (listedIn th said).map (·.get.2) = counts at hd
  revert he hd
  generalize listed 1000000 = f
  intro he hd
  have none_ : (sharing cut counts).defs.toList = [] := rfl
  have h := rowsFrom_mean th (said.map fun p => (p.1, f p.2)) (sharing cut counts)
    (fun _ q hq => by simp [sharing] at hq) defs reg hp (by rw [none_, List.nil_append]; exact hd) (p.1, f p.2)
    (List.mem_map.mpr ⟨p, hm, rfl⟩)
  exact h.trans he

/-! ## The table a host reads -/

/-- The table that reading a text makes on another: each definition read is put in it, a later one of a name in the
place of an earlier. A PART's statements are its own file's, and a DOC defines nothing. -/
def table (base : Defs) (ss : List Text.Stmt) : Defs := ss.foldl (fun t s => match s with
  | .def n v => t.insert n v
  | _ => t) base

/-- No name twice. -/
def distinct (seen : Std.HashSet String) : List String → Bool
  | [] => true
  | n :: ns => !seen.contains n && distinct (seen.insert n) ns

theorem distinct_not_mem : ∀ (ns : List String) (seen : Std.HashSet String), distinct seen ns = true →
    ∀ n ∈ ns, seen.contains n = false
  | [], _, _, _, h => by simp at h
  | m :: ns, seen, h, n, hn => by
    rw [distinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases List.mem_cons.mp hn with rfl | hn
    · exact h.1
    · have := distinct_not_mem ns _ h.2 n hn
      rw [Std.HashSet.contains_insert, Bool.or_eq_false_iff] at this
      exact this.2

theorem distinct_nodup : ∀ (ns : List String) (seen : Std.HashSet String), distinct seen ns = true → ns.Nodup
  | [], _, _ => List.nodup_nil
  | m :: ns, seen, h => by
    rw [distinct, Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, distinct_nodup ns _ h.2⟩
    have := distinct_not_mem ns _ h.2 m hm
    rw [Std.HashSet.contains_insert] at this
    simp at this

/-- What a table made of definitions with different names holds of a name: the definition read of it, or else what was
there before. -/
theorem table_get : ∀ (ds : List (String × V)) (base : Defs), (ds.map (·.1)).Nodup →
    HoldsAll (table base (ds.map fun d => .def d.1 d.2)) ds ∧
      ∀ k, k ∉ ds.map (·.1) → (table base (ds.map fun d => .def d.1 d.2))[k]? = base[k]?
  | [], _, _ => ⟨fun _ h => by simp at h, fun _ _ => rfl⟩
  | d :: ds, base, h => by
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨h1, h2⟩ := table_get ds (base.insert d.1 d.2) h.2
    have e : table base ((d :: ds).map fun d => .def d.1 d.2) =
        table (base.insert d.1 d.2) (ds.map fun d => .def d.1 d.2) := rfl
    rw [e]
    refine ⟨fun p hp => ?_, fun k hk => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · rw [h2 _ h.1]; simp
      · exact h1 p hp
    · rw [List.map_cons, List.mem_cons, not_or] at hk
      rw [h2 k hk.2, Std.HashMap.getElem?_insert]
      simp [Ne.symm hk.1]

/-- What the compile decides of the definitions it is to write: that no name stands twice among them and that each
number in them is one of the mu's. -/
def servable (ds : List (String × V)) : Bool :=
  distinct {} (ds.map (·.1)) && ds.all fun d => Text.fits d.2

/-- What the census prints of an app's definitions, as one text. -/
def appText (th cut : Nat) (said : List (String × V)) : String :=
  String.join ((rows th cut said).map fun d => Text.line d.1 d.2)

/-- THE PROGRAM SERVED IS THE PROGRAM SAID. Where the compile finds what it writes servable, the text it prints is read
by lambda's grammar (Text.file) as definitions; and over the table a host so makes on lambda/base, where the mu's forms
and lambda's are as lambda/base has them, each name the app is served under means the value the compile was given for
it, which is the value the theorems are about. -/
theorem served_means (th cut : Nat) (said : List (String × V)) (hs : servable (rows th cut said) = true) :
    ∃ ss, Text.file (appText th cut said) = some ss ∧ ∀ (base : Defs) (reg : Reg), Plain (table base ss) →
      ∀ p ∈ said, Den (table base ss) reg (.s p.1) = Den (table base ss) reg p.2 := by
  rw [servable, Bool.and_eq_true, List.all_eq_true] at hs
  refine ⟨_, Text.read_written _ hs.2, fun base reg hp => rows_mean th cut said _ reg hp ?_⟩
  exact (table_get _ base (distinct_nodup _ _ hs.1)).1

end Core
