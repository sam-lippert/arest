/-
THE CALENDAR THAT THE DEFINITIONS OF TIME COUNT WITH. ISO 8601 counts every year by the Gregorian calendar: a year has a
leap day where four divides it, but not where a hundred does, unless four hundred does too. Days are counted from
1970-01-01. To find a day's date the year is taken from March on, so that the leap day ends it, and the years in eras of 400,
which all have 146097 days (civil, as tpl:civil does it); daysTo goes the other way (time:days). Each undoes the other
(daysTo_civil, civil_daysTo), and the day after a date is the one that the calendar has after it (civil_next).
-/
namespace Core.Dates

/-- Whether a year has a 29 February. -/
def leap (y : Int) : Bool := decide (y % 4 = 0) && (!decide (y % 100 = 0) || decide (y % 400 = 0))

/-- The days of a month. -/
def monthDays (y m : Int) : Int :=
  if m = 2 then (if leap y then 29 else 28) else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- A date of the calendar. -/
def Valid (y m d : Int) : Prop := 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ monthDays y m

/-- The year of its era of 400 in which a day of that era falls, years counted from March. -/
def yearOf (e : Int) : Int := (e - e / 1460 + e / 36524 - e / 146096) / 365

/-- The days of an era before its year n. -/
def before (n : Int) : Int := 365 * n + n / 4 - n / 100

theorem before_le {a b : Int} (h : a + 1 ≤ b) : before a + 365 ≤ before b := by unfold before; omega

theorem yearOf_range (e : Int) (h0 : 0 ≤ e) (h1 : e < 146097) :
    0 ≤ yearOf e ∧ yearOf e ≤ 399 ∧ before (yearOf e) ≤ e ∧ (e < before (yearOf e + 1) ∨ yearOf e = 399) := by
  unfold yearOf before
  generalize ha : e / 1460 = a
  generalize hb : e / 36524 = b
  generalize hc : e / 146096 = c
  generalize hy : (e - a + b - c) / 365 = y
  generalize hf : y / 4 = f
  generalize hg : y / 100 = g
  generalize hf' : (y + 1) / 4 = f'
  generalize hg' : (y + 1) / 100 = g'
  have a1 : 1460 * a ≤ e ∧ e ≤ 1460 * a + 1459 := by omega
  have b1 : 36524 * b ≤ e ∧ e ≤ 36524 * b + 36523 := by omega
  have y1 : 365 * y ≤ e - a + b - c ∧ e - a + b - c ≤ 365 * y + 364 := by omega
  have f1 : 4 * f ≤ y ∧ y ≤ 4 * f + 3 := by omega
  have g1 : 100 * g ≤ y ∧ y ≤ 100 * g + 99 := by omega
  have f2 : 4 * f' ≤ y + 1 ∧ y + 1 ≤ 4 * f' + 3 := by omega
  have g2 : 100 * g' ≤ y + 1 ∧ y + 1 ≤ 100 * g' + 99 := by omega
  have c1 : (c = 0 ∧ e ≤ 146095) ∨ (c = 1 ∧ e = 146096) := by omega
  clear ha hb hc hy hf hg hf' hg'
  have hb2 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  have lo : 0 ≤ y := by rcases hb2 with rfl | rfl | rfl | rfl | rfl <;> rcases c1 with ⟨rfl, c1⟩ | ⟨rfl, c1⟩ <;> omega
  have hi : y ≤ 399 := by rcases hb2 with rfl | rfl | rfl | rfl | rfl <;> rcases c1 with ⟨rfl, c1⟩ | ⟨rfl, c1⟩ <;> omega
  have fa : f ≤ a := by rcases hb2 with rfl | rfl | rfl | rfl | rfl <;> rcases c1 with ⟨rfl, c1⟩ | ⟨rfl, c1⟩ <;> omega
  refine ⟨lo, hi, ?_, ?_⟩
  · by_cases h : b ≤ g
    · rcases c1 with ⟨rfl, c1⟩ | ⟨rfl, c1⟩ <;> omega
    · have : y ≤ 100 * b - 1 := by omega
      omega
  · rcases c1 with ⟨rfl, c1⟩ | ⟨rfl, c1⟩
    · left
      have fb : a ≤ f' := by rcases hb2 with rfl | rfl | rfl | rfl | rfl <;> omega
      by_cases h : g' ≤ b
      · omega
      · have : 100 * b + 100 ≤ y + 1 := by omega
        have : 25 * g' ≤ f' := by omega
        omega
    · right; omega

/-- The years from March to March lie one after another: a day is in one of them only. -/
theorem before_mono {a b : Int} (h : a ≤ b) : before a ≤ before b := by unfold before; omega

/-- The year of a day is the one whose days before it, and no more than its own, have passed. -/
theorem yearOf_eq {e n : Int} (h0 : 0 ≤ n) (h1 : n ≤ 399) (h2 : before n ≤ e) (h3 : e < before (n + 1) ∨ (n = 399 ∧ e ≤ 146096)) : yearOf e = n := by
  have e0 : 0 ≤ e := by have := before_mono h0; unfold before at *; omega
  have e1 : e < 146097 := by
    rcases h3 with h3 | h3
    · have := before_mono (show n + 1 ≤ 400 by omega); unfold before at *; omega
    · omega
  obtain ⟨y0, y1, y2, y3⟩ := yearOf_range e e0 e1
  generalize yearOf e = y at *
  by_cases a : y < n
  · have := before_mono (show y + 1 ≤ n by omega); omega
  · by_cases b : n < y
    · have := before_mono (show n + 1 ≤ y by omega); omega
    · omega

/-- The days of a year from March before its month p, March being 0. -/
def passed (p : Int) : Int := (153 * p + 2) / 5

/-- The month, from March, in which a day of such a year falls. -/
def monthOf (r : Int) : Int := (5 * r + 2) / 153

theorem monthOf_range (r : Int) (h0 : 0 ≤ r) (h1 : r ≤ 365) :
    0 ≤ monthOf r ∧ monthOf r ≤ 11 ∧ passed (monthOf r) ≤ r ∧ r < passed (monthOf r + 1) := by unfold monthOf passed; omega

theorem monthOf_eq {r p : Int} (h2 : passed p ≤ r) (h3 : r < passed (p + 1)) : monthOf r = p := by unfold monthOf passed at *; omega

/-- The date that is x days after 1970-01-01. -/
def civil (x : Int) : Int × Int × Int :=
  let z := x + 719468
  let era := z / 146097
  let e := z % 146097
  let y := yearOf e
  let r := e - before y
  let p := monthOf r
  (y + era * 400 + (if p < 10 then 0 else 1), if p < 10 then p + 3 else p - 9, r - passed p + 1)

/-- The days from 1970-01-01 to a date. -/
def daysTo (y m d : Int) : Int :=
  let y' := y - (if m < 3 then 1 else 0)
  let p := if m < 3 then m + 9 else m - 3
  y' / 400 * 146097 + (before (y' % 400) + (passed p + d - 1)) - 719468

theorem rest_range (e : Int) (h0 : 0 ≤ e) (h1 : e < 146097) : 0 ≤ e - before (yearOf e) ∧ e - before (yearOf e) ≤ 365 := by
  obtain ⟨y0, y1, y2, y3⟩ := yearOf_range e h0 h1
  unfold before at *
  omega

/-- The days to the month p from March of the year y of an era, and q days on. -/
theorem daysTo_parts (era y p q : Int) (y0 : 0 ≤ y) (y1 : y ≤ 399) (p0 : 0 ≤ p) (p1 : p ≤ 11) :
    daysTo (y + era * 400 + (if p < 10 then 0 else 1)) (if p < 10 then p + 3 else p - 9) (q + 1) =
      era * 146097 + (before y + (passed p + q)) - 719468 := by
  unfold daysTo
  by_cases h : p < 10
  · simp only [h, ite_true, show ¬ p + 3 < 3 by omega, ite_false]
    rw [show (y + era * 400 + 0 - 0) / 400 = era by omega, show (y + era * 400 + 0 - 0) % 400 = y by omega, show p + 3 - 3 = p by omega]
    omega
  · simp only [h, ite_false, show p - 9 < 3 by omega, ite_true]
    rw [show (y + era * 400 + 1 - 1) / 400 = era by omega, show (y + era * 400 + 1 - 1) % 400 = y by omega, show p - 9 + 9 = p by omega]
    omega

/-- **Counted there and back.** The days to the date that is x days after 1970-01-01 are x. -/
theorem daysTo_civil (x : Int) : daysTo (civil x).1 (civil x).2.1 (civil x).2.2 = x := by
  have e0 := Int.emod_nonneg (x + 719468) (show (146097 : Int) ≠ 0 by omega)
  have e1 := Int.emod_lt_of_pos (x + 719468) (show (0 : Int) < 146097 by omega)
  obtain ⟨y0, y1, -, -⟩ := yearOf_range _ e0 e1
  obtain ⟨r0, r1⟩ := rest_range _ e0 e1
  obtain ⟨p0, p1, -, -⟩ := monthOf_range _ r0 r1
  simp only [civil]
  rw [daysTo_parts _ _ _ _ y0 y1 p0 p1]
  omega

/-- The days of the year n of an era, from March: one more where the February it ends with is a leap year's. -/
theorem before_succ (era n : Int) (n0 : 0 ≤ n) (n1 : n ≤ 399) :
    before (n + 1) + (if n = 399 then 1 else 0) = before n + 365 + (if leap (n + era * 400 + 1) then 1 else 0) := by
  have l4 : (n + era * 400 + 1) % 4 = (n + 1) % 4 := by omega
  have l1 : (n + era * 400 + 1) % 100 = (n + 1) % 100 := by omega
  have l0 : (n + era * 400 + 1) % 400 = (n + 1) % 400 := by omega
  unfold leap before
  rw [l4, l1, l0]
  by_cases f : n = 399
  · subst f; decide
  rw [ite_eq_right f]
  by_cases a : (n + 1) % 4 = 0 <;> by_cases b : (n + 1) % 100 = 0 <;> by_cases c : (n + 1) % 400 = 0 <;>
    simp [a, b, c] <;> omega

/-- A date as the month p from March of the year n of an era, and the day after q others. -/
theorem parts_of {y m d : Int} (h : Valid y m d) : ∃ era n p q : Int, 0 ≤ n ∧ n ≤ 399 ∧ 0 ≤ p ∧ p ≤ 11 ∧
    y = n + era * 400 + (if p < 10 then 0 else 1) ∧ m = (if p < 10 then p + 3 else p - 9) ∧ d = q + 1 ∧
    0 ≤ q ∧ passed p + q < passed (p + 1) ∧ before n + (passed p + q) < before (n + 1) + (if n = 399 then 1 else 0) := by
  obtain ⟨m0, m1, d0, d1⟩ := h
  by_cases hm : m < 3
  · refine ⟨(y - 1) / 400, (y - 1) % 400, m + 9, d - 1, by omega, by omega, by omega, by omega, ?_, ?_, by omega, by omega, ?_, ?_⟩
    · rw [ite_eq_right (by omega)]; omega
    · rw [ite_eq_right (by omega)]; omega
    · unfold monthDays at d1; unfold passed
      rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
      · simp only [show ¬ (1 : Int) = 2 by omega, show ¬ ((1 : Int) = 4 ∨ (1 : Int) = 6 ∨ (1 : Int) = 9 ∨ (1 : Int) = 11) by omega, ite_false] at d1; omega
      · simp only [ite_true] at d1; split at d1 <;> omega
    · rw [before_succ ((y - 1) / 400) _ (by omega) (by omega), show (y - 1) % 400 + (y - 1) / 400 * 400 + 1 = y by omega]
      unfold monthDays at d1; unfold passed
      rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
      · simp only [show ¬ (1 : Int) = 2 by omega, show ¬ ((1 : Int) = 4 ∨ (1 : Int) = 6 ∨ (1 : Int) = 9 ∨ (1 : Int) = 11) by omega, ite_false] at d1; split <;> omega
      · simp only [ite_true] at d1; split at d1 <;> simp only [*, ite_true, ite_false, Bool.false_eq_true] <;> omega
  · have big : passed (m - 3) + (d - 1) < passed (m - 3 + 1) := by
      unfold monthDays at d1; unfold passed
      rw [ite_eq_right (by omega)] at d1
      rcases (show m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 by omega) with h | h | h | h | h | h | h | h | h | h <;>
        subst h <;> simp at d1 <;> omega
    refine ⟨y / 400, y % 400, m - 3, d - 1, by omega, by omega, by omega, by omega, ?_, ?_, by omega, by omega, big, ?_⟩
    · rw [ite_eq_left (by omega)]; omega
    · rw [ite_eq_left (by omega)]; omega
    · have : passed (m - 3 + 1) ≤ 306 := by unfold passed; omega
      unfold before; split <;> omega

/-- **Dated there and back.** The date that as many days after 1970-01-01 as a date's is the date. -/
theorem civil_daysTo {y m d : Int} (h : Valid y m d) : civil (daysTo y m d) = (y, m, d) := by
  obtain ⟨era, n, p, q, n0, n1, p0, p1, rfl, rfl, rfl, q0, q1, r1⟩ := parts_of h
  rw [daysTo_parts era n p q n0 n1 p0 p1]
  have pp : 0 ≤ passed p := by unfold passed; omega
  have b0 : 0 ≤ before n := by unfold before; omega
  have top : before n + (passed p + q) < 146097 := by
    have := before_mono (show n + 1 ≤ 400 by omega)
    have e : before 400 = 146096 := by decide
    split at r1 <;> omega
  have hy : yearOf (before n + (passed p + q)) = n := yearOf_eq n0 n1 (by omega) (by split at r1 <;> omega)
  have hp : monthOf (passed p + q) = p := monthOf_eq (by omega) q1
  unfold civil
  simp only
  rw [show (era * 146097 + (before n + (passed p + q)) - 719468 + 719468) / 146097 = era by omega,
    show (era * 146097 + (before n + (passed p + q)) - 719468 + 719468) % 146097 = before n + (passed p + q) by omega, hy,
    show before n + (passed p + q) - before n = passed p + q by omega, hp, show passed p + q - passed p + 1 = q + 1 by omega]

/-- The date a civil day gives is one of the calendar. -/
theorem civil_valid (x : Int) : Valid (civil x).1 (civil x).2.1 (civil x).2.2 := by
  have e0 := Int.emod_nonneg (x + 719468) (show (146097 : Int) ≠ 0 by omega)
  have e1 := Int.emod_lt_of_pos (x + 719468) (show (0 : Int) < 146097 by omega)
  obtain ⟨y0, y1, y2, y3⟩ := yearOf_range _ e0 e1
  obtain ⟨r0, r1⟩ := rest_range _ e0 e1
  obtain ⟨p0, p1, p2, p3⟩ := monthOf_range _ r0 r1
  have s := before_succ ((x + 719468) / 146097) _ y0 y1
  simp only [civil]
  generalize (x + 719468) / 146097 = era at *
  generalize hr : (x + 719468) % 146097 - before (yearOf ((x + 719468) % 146097)) = r at *
  have last : r < 365 + (if leap (yearOf ((x + 719468) % 146097) + era * 400 + 1) = true then 1 else 0) := by
    generalize (if leap (yearOf ((x + 719468) % 146097) + era * 400 + 1) = true then 1 else 0 : Int) = l at *
    by_cases f : yearOf ((x + 719468) % 146097) = 399
    · rw [f] at s hr; rw [ite_eq_left rfl] at s
      have : before (399 + 1) = 146096 := by decide
      omega
    · rw [ite_eq_right f] at s; omega
  clear hr s y3 y2
  generalize yearOf ((x + 719468) % 146097) = n at *
  generalize monthOf r = p at *
  unfold Valid monthDays
  by_cases h : p < 10
  · simp only [h, ite_true]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [ite_eq_right (by omega)]
    unfold passed at *
    split <;> omega
  · simp only [h, ite_false]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rcases (show p = 10 ∨ p = 11 by omega) with rfl | rfl
    · unfold passed at *; simp only [show ¬ (10 : Int) - 9 = 2 by omega, show ¬ ((10 : Int) - 9 = 4 ∨ (10 : Int) - 9 = 6 ∨ (10 : Int) - 9 = 9 ∨ (10 : Int) - 9 = 11) by omega, ite_false]; omega
    · simp only [show (11 : Int) - 9 = 2 by omega, ite_true]
      unfold passed
      split at last <;> rename_i z <;> simp only [z, ite_true, ite_false, Bool.false_eq_true] <;> omega

/-- The day after a date. -/
def next (c : Int × Int × Int) : Int × Int × Int :=
  if c.2.2 < monthDays c.1 c.2.1 then (c.1, c.2.1, c.2.2 + 1) else if c.2.1 < 12 then (c.1, c.2.1 + 1, 1) else (c.1 + 1, 1, 1)

theorem monthDays_ge (y m : Int) : 28 ≤ monthDays y m := by unfold monthDays; repeat' split <;> omega

/-- The day after a date of the calendar is one too, and a day further from 1970-01-01. -/
theorem next_valid {y m d : Int} (h : Valid y m d) : Valid (next (y, m, d)).1 (next (y, m, d)).2.1 (next (y, m, d)).2.2 ∧
    daysTo (next (y, m, d)).1 (next (y, m, d)).2.1 (next (y, m, d)).2.2 = daysTo y m d + 1 := by
  obtain ⟨m0, m1, d0, d1⟩ := h
  unfold next
  by_cases a : d < monthDays y m
  · rw [ite_eq_left a]
    exact ⟨⟨m0, m1, by simp only; omega, by simp only; omega⟩, by unfold daysTo; simp only; omega⟩
  · rw [ite_eq_right a]
    have hd : d = monthDays y m := by omega
    by_cases b : m < 12
    · rw [ite_eq_left b]
      refine ⟨⟨by simp only; omega, by simp only; omega, by simp only; omega, by have := monthDays_ge y (m + 1); simp only; omega⟩, ?_⟩
      simp only
      by_cases f : m = 2
      · subst f
        have s := before_succ ((y - 1) / 400) ((y - 1) % 400) (by omega) (by omega)
        rw [show (y - 1) % 400 + (y - 1) / 400 * 400 + 1 = y by omega] at s
        have hd : d = 28 + (if leap y then 1 else 0) := by rw [hd]; unfold monthDays; simp only [ite_true]; split <;> rfl
        rw [hd]
        generalize (if leap y = true then 1 else 0 : Int) = l at *
        unfold daysTo
        simp only [show (2 : Int) < 3 by omega, show ¬ (2 : Int) + 1 < 3 by omega, ite_true, ite_false]
        rw [show passed (2 + 1 - 3) = 0 by decide, show passed (2 + 9) = 337 by decide]
        by_cases g : (y - 1) % 400 = 399
        · rw [g] at s ⊢
          rw [show (y - 0) / 400 = (y - 1) / 400 + 1 by omega, show (y - 0) % 400 = 0 by omega]
          rw [show before (399 + 1) = 146096 by decide, ite_eq_left rfl] at s
          rw [show before 0 = 0 by decide]; omega
        · rw [ite_eq_right g] at s
          rw [show (y - 0) / 400 = (y - 1) / 400 by omega, show (y - 0) % 400 = (y - 1) % 400 + 1 by omega]; omega
      · rw [hd]; unfold monthDays daysTo; rw [ite_eq_right f]
        rcases (show m = 1 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 by omega) with h | h | h | h | h | h | h | h | h | h <;>
          subst h <;> simp [passed] <;> omega
    · obtain rfl : m = 12 := by omega
      rw [ite_eq_right b]
      refine ⟨⟨by simp only; omega, by simp only; omega, by simp only; omega, by have := monthDays_ge (y + 1) 1; simp only; omega⟩, ?_⟩
      rw [hd]; unfold monthDays daysTo; simp [passed]; omega

/-- **The calendar.** Day 0 is 1970-01-01, and each day's date is the one after the day before's. -/
theorem civil_zero : civil 0 = (1970, 1, 1) := by decide

theorem civil_next (x : Int) : civil (x + 1) = next (civil x) := by
  obtain ⟨v, e⟩ := next_valid (civil_valid x)
  have b := civil_daysTo v
  rw [e, daysTo_civil] at b
  exact b

end Core.Dates
