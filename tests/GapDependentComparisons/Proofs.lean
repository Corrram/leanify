import GapDependentComparisons.Article

namespace GapDependentComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I, i, B, b, x, y⟩ h
  change Sigma.LT x y at h
  change Sigma.LE x y
  cases h with
  | fiber j a c hac => exact Sigma.LE.fiber j a c (le_of_lt hac)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I, i, B, b, x, y⟩ h
  change Sigma.LT x y at h
  change Sigma.Lex (· < ·) (fun _ => (· < ·)) x y
  cases h with
  | fiber _ a c hac => exact Sigma.Lex.right a c hac⟩

end GapDependentComparisons.Proofs
