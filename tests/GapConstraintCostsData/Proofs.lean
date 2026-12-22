import GapConstraintCostsData.Article

namespace GapConstraintCostsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro D t m rfl n rfl
  apply Nat.cast_le.mpr
  simpa only [Set.image_univ, Set.ncard_univ, Nat.card_fin] using Set.ncard_image_le (f := t.2.2.app) (Set.finite_univ)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D t
  funext x
  simp [ValuedCSP.Instance.evalSolution, ValuedCSP.Term.evalSolution, Function.comp_def]⟩

end GapConstraintCostsData.Proofs
