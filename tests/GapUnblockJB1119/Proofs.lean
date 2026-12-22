import GapUnblockJB1119.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1119.Proofs
open GapUnblockJB1119 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ z
  exact map_smul (ZeroAtInftyContinuousMap.unitizationLinearEquiv X ℂ ℂ) z.c z.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _ z
  exact map_mul (ZeroAtInftyContinuousMap.unitizationRingEquiv X ℂ) z.f z.g⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ _ z
  exact (ZeroAtInftyContinuousMap.unitizationAlgEquiv X ℂ ℂ).commutes z.c⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ _ z
  exact map_star (ZeroAtInftyContinuousMap.unitizationStarAlgEquiv X ℂ ℂ) z.f⟩

end GapUnblockJB1119.Proofs
