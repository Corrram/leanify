import GapRelativeDegrees.Article

namespace GapRelativeDegrees.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ d h
  exact (congrArg (Nat.cast : ℕ → ℝ) (Subfield.relfinrank_eq_one_of_le h)).trans Nat.cast_one⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ d h
  exact Subfield.relfinrank_eq_one_iff.mp (Nat.cast_injective (R := ℝ) (h.trans Nat.cast_one.symm))⟩

end GapRelativeDegrees.Proofs
