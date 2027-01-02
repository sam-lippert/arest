import LambdaHost.Core.AppSteps
import LambdaHost.Core.Unbounded

/-! # Where nothing keeps an app from it, the limit holds

The conditions of the limit (Taken) hold of an app of which nothing else is told (unbounded). Of a sum or an average it is
left to say that its values add up to the same in any order, as they do where each sum on the way is exact. -/
namespace Core.Change
open Join (JRule Leg Arg)

theorem Taken.of {A : Serve.App} {w : List (JRule × String)} {ps : List Sql.Place} (h : unbounded A ps = [])
    (sums : ∀ a ∈ A.whole.aggs, a.op = .sum ∨ a.op = .avg → a.Sym) : Taken A w ps := by
  have read : ∀ k, (Std.HashSet.ofList ((sourceOf A).S.lits.map (·.1))).contains k = (sourceOf A w).lit k := fun k => by
    rw [Std.HashSet.contains_ofList, List.contains_eq_any_beq, List.any_map]
    exact congrArg (List.any _) (funext fun f => by simp only [Function.comp]; exact Bool.beq_comm)
  have heads : (sourceOf A).S.rules.map (·.head) ++ (sourceOf A).folds.map (·.1.head) = (sourceOf A w).heads := rfl
  simp only [unbounded, read, heads, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  have name : ∀ {c : Bool} {s : String}, (if c then ([] : List String) else [s]) = [] → c = true := fun {c s} e => by
    cases c with
    | true => rfl
    | false => cases e
  have said : ∀ {x y : List Leg}, ¬ (x != y) = true → x = y := fun h => by simpa using h
  refine ⟨name h1, fun r hr => said (h2 r hr), fun a ha => ⟨said (h3 a ha), (Join.safeB_iff _).mp (by simpa using h4 a ha), ?_, by simpa [Agg.ARule.WF] using h5 a ha⟩,
    ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n k hk t e => ?_⟩, fun k j hk => by simpa using h10 _ hk, fun k hk => by simpa using h11 k hk,
    by rw [h12]; rfl, fun x hx => by simpa using h13 x hx⟩
  · cases e : a.op with
    | count => exact Agg.sym_count e
    | sum => exact sums a ha (.inl e)
    | avg => exact sums a ha (.inr e)
    | max => exact Agg.sym_max e
    | min => exact Agg.sym_min e
    | «calc» f => exact Agg.sym_calc (by rw [e]; rfl)
  · have := name h6
    simpa [n] using this
  · have := name h7
    simpa [n] using this
  · have := name h8
    simpa [n] using this
  · rw [ite_eq_right n, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h9
    refine h9 k (List.mem_append.mpr hk) ?_
    rw [e, List.isPrefixOf_iff_prefix, String.toList_append (s := A.ik ++ " ")]
    exact List.prefix_append _ _

end Core.Change
