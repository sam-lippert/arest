import LambdaHost.Core.Way
import LambdaHost.Core.LibraryCost

/-! # A program's bound is a way -/
namespace Core.Reach
open Mu Algebra
section
variable {defs : Defs} {reg : Reg}

/-- **That it does within the program's bound is a way too.** -/
theorem Way.runs {G : Tariff} (hB : OnBase defs) (hG : FairGiven G) : Way (Runs defs reg (library G)) :=
  have hp : Paid defs (library G) := ⟨hB, library_fair hG⟩
  { pure := fun hu h => .pure hp hu h
    comp := fun hg hf => .comp hp hg hf
    pair := fun hf hg => .pair hp hf hg
    each := fun h => .each hp h
    cond := fun hq hf hg => .cond hp hq hf hg
    once := fun small => .once hp (fun xs => ⟨dedupK_le xs, by
      have := massL_sublist (dedupL_sublist xs)
      simp only [library, ite_eq_left (show "dedup" ∈ ours by decide)]
      rw [mass_q, mass_q, show oursM "dedup" (1 + massL xs) = 1 + massL xs + 1 from rfl]; omega⟩) small }

end
end Core.Reach
