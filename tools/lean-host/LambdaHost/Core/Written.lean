import LambdaHost.Core.Share
import LambdaHost.Text
/-
THE DEFINITIONS WRITTEN MEAN THE DEFINITIONS SAID. The census is given an app's definitions as the values the theorems
are about, and writes them so that each form too long for one definition is a definition of its own that the others call
by name (Core.Share: rows). Backus's names stand for what DEFS holds of them (13.3.2), so a name put where a form stood
means what the form means. shareV_means proves that of each form the writer names, written_means of a definition, and
rows_mean of all of them: under any table that holds the definitions written, and leaves the mu's forms and lambda's
CONS and CONST as lambda/base has them, each definition said, called by its name, means the value said.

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
  atKey : defs["theta:at_key"]? = some atKeyBody
  hasKey : defs["theta:has_key"]? = some hasKeyBody

/-- The forms the writer finds by their hash are definitions it has written. -/
def Sharing.Inv (st : Sharing) : Prop := ∀ h, ∀ p ∈ st.named.getD h [], p ∈ st.defs.toList

theorem holds_of_prefix {defs : Defs} {st st' : Sharing} (h : ∃ l, st'.defs.toList = st.defs.toList ++ l)
    (hd : HoldsAll defs st'.defs.toList) : HoldsAll defs st.defs.toList := by
  obtain ⟨l, hl⟩ := h
  exact fun p hp => hd p (by rw [hl]; exact List.mem_append_left _ hp)

theorem nameV_means (fpos : Bool) (st : Sharing) (body : V) (hI : st.Inv) :
    (nameV fpos st body).1.Inv ∧
    (∃ l, (nameV fpos st body).1.defs.toList = st.defs.toList ++ l) ∧
    ∀ (defs : Defs) (reg : Reg), HoldsAll defs (nameV fpos st body).1.defs.toList →
      Den defs reg (nameV fpos st body).2 = Den defs reg body := by
  unfold nameV
  split
  · simp only
    split
    · rename_i p hp
      refine ⟨hI, ⟨[], by simp⟩, fun defs reg hd => ?_⟩
      have hm := List.mem_of_find?_eq_some hp
      have hv : p.2 = body := eq_of_veq _ _ (by have := List.find?_some hp; exact this)
      rw [Den_def defs reg (hd p (hI _ p hm)), hv]
    · refine ⟨?_, ⟨[_], by simp; rfl⟩, fun defs reg hd => ?_⟩
      · intro h' p hp
        simp only [Std.HashMap.getD_insert] at hp
        simp only [Array.toList_push, List.mem_append, List.mem_singleton]
        split at hp
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact .inr rfl
          · exact .inl (hI _ p hp)
        · exact .inl (hI _ p hp)
      · exact Den_def defs reg
          (hd (formName (hashV body) (st.named.getD (hashV body) []).length, body) (by simp))
  · exact ⟨hI, ⟨[], by simp⟩, fun _ _ _ => rfl⟩

theorem prefix_trans {a b c : List (String × V)} (h : ∃ l, b = a ++ l) (h' : ∃ l, c = b ++ l) : ∃ l, c = a ++ l := by
  obtain ⟨l, rfl⟩ := h
  obtain ⟨l', rfl⟩ := h'
  exact ⟨l ++ l', by simp⟩

theorem shareV_form {xs : List V} (h : isForm xs = true) (fpos : Bool) (st : Sharing) :
    shareV fpos st (.q ⟨xs⟩) = nameV fpos (shareL st xs).1 (.q ⟨(shareL st xs).2⟩) := by
  rw [shareV, ite_eq_left h]

theorem shareV_other {xs : List V} (h : ¬isForm xs = true) (fpos : Bool) (st : Sharing) :
    shareV fpos st (.q ⟨xs⟩) = nameV fpos st (.q ⟨xs⟩) := by
  rw [shareV, ite_eq_right h]

theorem shareL_small {st : Sharing} {x : V} (h : (st.cut != 0 && restV st.cut x != 0) = true) (xs : List V) :
    shareL st (x :: xs) = ((shareL st xs).1, x :: (shareL st xs).2) := by
  rw [shareL, ite_eq_left h]

theorem shareL_cons {st : Sharing} {x : V} (h : ¬(st.cut != 0 && restV st.cut x != 0) = true) (xs : List V) :
    shareL st (x :: xs) =
      ((shareL (shareV true st x).1 xs).1, (shareV true st x).2 :: (shareL (shareV true st x).1 xs).2) := by
  rw [shareL, ite_eq_right h]

/-- The first member of a form, its name, is handed on. -/
theorem shareL_head (st : Sharing) (h : String) (as : List V) : ∃ bs, (shareL st (.s h :: as)).2 = .s h :: bs := by
  by_cases hc : (st.cut != 0 && restV st.cut (.s h) != 0) = true
  · rw [shareL_small hc]; exact ⟨_, rfl⟩
  · rw [shareL_cons hc, shareV]
    · exact ⟨_, rfl⟩
    · exact nofun

mutual
/-- THE NAMED FORM MEANS THE FORM: under every table that holds the definitions the writer has written by then. -/
theorem shareV_means : ∀ (v : V) (fpos : Bool) (st : Sharing), st.Inv →
    (shareV fpos st v).1.Inv ∧ (∃ l, (shareV fpos st v).1.defs.toList = st.defs.toList ++ l) ∧
    ∀ (defs : Defs) (reg : Reg), Plain defs → HoldsAll defs (shareV fpos st v).1.defs.toList →
      Den defs reg (shareV fpos st v).2 = Den defs reg v
  | .s _, _, st, hI => by
    rw [shareV]
    · exact ⟨hI, ⟨[], by simp⟩, fun _ _ _ _ => rfl⟩
    · exact nofun
  | .n _, _, st, hI => by
    rw [shareV]
    · exact ⟨hI, ⟨[], by simp⟩, fun _ _ _ _ => rfl⟩
    · exact nofun
  | .q ⟨xs⟩, fpos, st, hI => by
    by_cases hq : isForm xs = true
    · rw [shareV_form hq]
      rw [isForm_eq] at hq
      obtain ⟨h1, h2, h3⟩ := shareL_means xs st hI
      obtain ⟨g1, g2, g3⟩ := nameV_means fpos (shareL st xs).1 (.q ⟨(shareL st xs).2⟩) h1
      refine ⟨g1, prefix_trans h2 g2, fun defs reg hp hd => ?_⟩
      rw [g3 defs reg hd]
      have hh := h3 defs reg hp (holds_of_prefix g2 hd)
      match xs, hq, hh with
      | .s h :: as, hq, hh =>
        obtain ⟨bs, hbs⟩ := shareL_head st h as
        rw [hbs, List.map_cons, List.map_cons, List.cons.injEq] at hh
        rw [hbs]
        exact (Den_args defs reg hp.toBase hp.insert hp.while_ hq hh.2.symm).symm
      | [], hq, _ => simp [overForm] at hq
      | .n _ :: _, hq, _ => simp [overForm] at hq
      | .q _ :: _, hq, _ => simp [overForm] at hq
    · rw [shareV_other hq]
      obtain ⟨g1, g2, g3⟩ := nameV_means fpos st (.q ⟨xs⟩) hI
      exact ⟨g1, g2, fun defs reg _ hd => g3 defs reg hd⟩
theorem shareL_means : ∀ (xs : List V) (st : Sharing), st.Inv →
    (shareL st xs).1.Inv ∧ (∃ k, (shareL st xs).1.defs.toList = st.defs.toList ++ k) ∧
    ∀ (defs : Defs) (reg : Reg), Plain defs → HoldsAll defs (shareL st xs).1.defs.toList →
      (shareL st xs).2.map (Den defs reg) = xs.map (Den defs reg)
  | [], st, hI => by rw [shareL]; exact ⟨hI, ⟨[], by simp⟩, fun _ _ _ _ => rfl⟩
  | x :: xs, st, hI => by
    by_cases hc : (st.cut != 0 && restV st.cut x != 0) = true
    · rw [shareL_small hc]
      obtain ⟨g1, g2, g3⟩ := shareL_means xs st hI
      refine ⟨g1, g2, fun defs reg hp hd => ?_⟩
      simp only [List.map_cons]
      rw [g3 defs reg hp hd]
    · rw [shareL_cons hc]
      obtain ⟨h1, h2, h3⟩ := shareV_means x true st hI
      obtain ⟨g1, g2, g3⟩ := shareL_means xs (shareV true st x).1 h1
      refine ⟨g1, prefix_trans h2 g2, fun defs reg hp hd => ?_⟩
      simp only [List.map_cons]
      rw [g3 defs reg hp hd, h3 defs reg hp (holds_of_prefix g2 hd)]
end

/-- A definition written after others means, by its name, the value given for it. -/
theorem written_means (st : Sharing) (name : String) (v : V) (hI : st.Inv) :
    (written st name v).Inv ∧ (∃ l, (written st name v).defs.toList = st.defs.toList ++ l) ∧
    ∀ (defs : Defs) (reg : Reg), Plain defs → HoldsAll defs (written st name v).defs.toList →
      Den defs reg (.s name) = Den defs reg v := by
  obtain ⟨h1, h2, h3⟩ := shareV_means v false st hI
  have e : written st name v =
      { (shareV false st v).1 with defs := (shareV false st v).1.defs.push (name, (shareV false st v).2) } := rfl
  rw [e]
  refine ⟨fun h p hp => ?_, prefix_trans h2 ⟨[_], by simp; rfl⟩, fun defs reg hp hd => ?_⟩
  · simp only [Array.toList_push, List.mem_append]
    exact .inl (h1 h p hp)
  · rw [Den_def defs reg (hd (name, (shareV false st v).2) (by simp))]
    exact h3 defs reg hp fun q hq => hd q (by simp only [Array.toList_push, List.mem_append]; exact .inl hq)

/-- What is said of a name, written after others with its lists of functions one construction each, means by that name
what is said. -/
theorem writtenOf_means (st : Sharing) (p : String × (Unit → V)) (hI : st.Inv) :
    (writtenOf st p).Inv ∧ (∃ l, (writtenOf st p).defs.toList = st.defs.toList ++ l) ∧
    ∀ (defs : Defs) (reg : Reg), Plain defs → HoldsAll defs (writtenOf st p).defs.toList →
      Den defs reg (.s p.1) = Den defs reg (p.2 ()) := by
  obtain ⟨h1, h2, h3⟩ := written_means st p.1 (listed 1000000 (p.2 ())) hI
  refine ⟨h1, h2, fun defs reg hp hd => ?_⟩
  rw [h3 defs reg hp hd]
  exact Den_listed defs reg hp.toBase hp.insert hp.while_ hp.apndl hp.atKey hp.hasKey 1000000 (p.2 ())

/-- THE DEFINITIONS WRITTEN MEAN THE DEFINITIONS SAID, whatever values a form is left with and however often two forms'
hashes agree: each written after others, with the forms these named. -/
theorem fold_means : ∀ (said : List (String × (Unit → V))) (st : Sharing), st.Inv →
    (∃ l, (said.foldl writtenOf st).defs.toList = st.defs.toList ++ l) ∧
    ∀ (defs : Defs) (reg : Reg), Plain defs → HoldsAll defs (said.foldl writtenOf st).defs.toList →
      ∀ p ∈ said, Den defs reg (.s p.1) = Den defs reg (p.2 ())
  | [], _, _ => ⟨⟨[], by simp⟩, fun _ _ _ _ _ h => by simp at h⟩
  | d :: said, st, hI => by
    obtain ⟨h1, h2, h3⟩ := writtenOf_means st d hI
    obtain ⟨g2, g3⟩ := fold_means said (writtenOf st d) h1
    refine ⟨prefix_trans h2 g2, fun defs reg hp hd p hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h3 defs reg hp (holds_of_prefix g2 hd)
    · exact g3 defs reg hp hd p hm

/-- Pairs looked at side by side are all looked at. -/
theorem alike_same {n : Nat} (hn : 0 < n) {ps : List (V × V)} (h : alike n ps = true) : ∀ p ∈ ps, p.1 = p.2 := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  simp only [alike, List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply] at h
  have hq : i / n < ps.length / n + 1 := by have := Nat.div_le_div_right (c := n) (Nat.le_of_lt hi); omega
  have part : (((ps.drop (i / n * n)).take n).all fun p => veq p.1 p.2) = true := h (i / n) hq
  refine eq_of_veq _ _ (List.all_eq_true.mp part _ ?_)
  rw [List.mem_iff_getElem]
  have hd := Nat.div_add_mod i n
  have hm := Nat.mod_lt i hn
  have hc : i / n * n + i % n = i := by rw [Nat.mul_comm]; exact hd
  refine ⟨i % n, by simp only [List.length_take, List.length_drop]; omega, ?_⟩
  simp only [List.getElem_take, List.getElem_drop, hc]

/-- Where each other body of a name is its first, definitions put together hold each of them. -/
theorem joinedFrom_mem : ∀ (ds : List (String × V)) (seen : Std.HashMap String V) (out : Array (String × V))
    (others : List (V × V)), (∀ k v, seen[k]? = some v → (k, v) ∈ out.toList) →
      (∀ p ∈ (joinedFrom seen out others ds).2, p.1 = p.2) →
      (∀ d ∈ out.toList, d ∈ (joinedFrom seen out others ds).1.toList) ∧ (∀ p ∈ others, p.1 = p.2) ∧
        ∀ d ∈ ds, d ∈ (joinedFrom seen out others ds).1.toList
  | [], _, _, _, _, h => ⟨fun _ hd => hd, h, fun _ hd => by simp at hd⟩
  | d :: ds, seen, out, others, hs, h => by
    rw [joinedFrom] at h ⊢
    split at h
    · rename_i v hv
      obtain ⟨h1, h2, h3⟩ := joinedFrom_mem ds seen out _ hs h
      refine ⟨h1, fun p hp => h2 p (List.mem_cons_of_mem _ hp), fun e hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · have same : v = e.2 := h2 _ List.mem_cons_self
        have here : (e.1, v) = e := by rw [same]
        exact here ▸ h1 _ (hs _ v hv)
      · exact h3 e hm
    · rename_i hv
      obtain ⟨h1, h2, h3⟩ := joinedFrom_mem ds _ _ others (fun k v hk => by
        rw [Std.HashMap.getElem?_insert] at hk
        simp only [Array.toList_push, List.mem_append, List.mem_singleton]
        split at hk
        · rename_i e
          rw [beq_iff_eq] at e
          rw [Option.some.injEq] at hk
          exact .inr (by rw [← e, ← hk])
        · exact .inl (hs k v hk)) h
      refine ⟨fun e hm => h1 e (by simp [hm]), h2, fun e hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact h1 _ (by simp)
      · exact h3 e hm

/-- Definitions put together hold each of them. -/
theorem joined_mem {ds : List (String × V)} {all : Array (String × V)} (h : joined ds = some all) :
    ∀ d ∈ ds, d ∈ all.toList := by
  unfold joined at h
  dsimp only at h
  split at h
  · rename_i ha
    rw [Option.some.injEq] at h
    subst h
    exact (joinedFrom_mem ds {} #[] [] (fun k v hk => by simp at hk) (alike_same (by decide) ha)).2.2
  · cases h

/-- Those written together, one after the other, are the definitions said. -/
theorem together_flatten : ∀ said, (together said).flatten = said
  | [] => rfl
  | d :: said => by
    have ih := together_flatten said
    simp only [together, List.foldr_cons] at ih ⊢
    split
    · rename_i he
      rw [he] at ih
      split
      · simpa using ih
      · rw [he]
        simpa using ih
    · simpa using ih

/-- Each definition said is among some written together. -/
theorem mem_together {p : String × (Unit → V)} {said : List (String × (Unit → V))} (h : p ∈ said) :
    ∃ ps ∈ together said, p ∈ ps := by
  rw [← together_flatten said] at h
  exact List.mem_flatten.mp h

/-- Under a table that holds each definition written, each definition said, called by its name, means the value said. -/
theorem rows_mean (cut : Nat) (said : List (String × (Unit → V))) (defs : Defs) (reg : Reg) (hp : Plain defs)
    (hd : HoldsAll defs (rows cut said)) : ∀ p ∈ said, Den defs reg (.s p.1) = Den defs reg (p.2 ()) := by
  have none_named : Sharing.Inv { cut } := fun _ q hq => by simp at hq
  intro p hm
  rw [rows] at hd
  split at hd
  · rename_i all hj
    obtain ⟨ps, hps, hm⟩ := mem_together hm
    refine (fold_means ps { cut } none_named).2 defs reg hp (fun d hm' => hd d ?_) p hm
    refine joined_mem hj d ?_
    exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨ps, hps, rfl⟩, hm'⟩
  · exact (fold_means said { cut } none_named).2 defs reg hp hd p hm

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

/-- What the census prints of the definitions written, as one text. -/
def appText (ds : List (String × V)) : String := String.join (ds.map fun d => Text.line d.1 d.2)

/-- THE PROGRAM SERVED IS THE PROGRAM SAID. Where the compile finds what it writes servable, the text it prints is read
by lambda's grammar (Text.file) as definitions; and over the table a host so makes on lambda/base, where the mu's forms
and lambda's are as lambda/base has them, each name the app is served under means the value the compile was given for
it, which is the value the theorems are about. -/
theorem served_means {cut : Nat} {said : List (String × (Unit → V))} (hs : servable (rows cut said) = true) :
    ∃ ss, Text.file (appText (rows cut said)) = some ss ∧ ∀ (base : Defs) (reg : Reg), Plain (table base ss) →
      ∀ p ∈ said, Den (table base ss) reg (.s p.1) = Den (table base ss) reg (p.2 ()) := by
  rw [servable, Bool.and_eq_true, List.all_eq_true] at hs
  refine ⟨_, Text.read_written _ hs.2, fun base reg hp => rows_mean cut said _ reg hp ?_⟩
  exact (table_get _ base (distinct_nodup _ _ hs.1)).1

end Core
