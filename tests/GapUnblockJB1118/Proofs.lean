import GapUnblockJB1118.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1118.Proofs
open GapUnblockJB1118 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ z
  exact ZeroAtInftyContinuousMap.unitizationEquiv_apply_infty z.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _ z
  exact ZeroAtInftyContinuousMap.unitizationEquiv_apply_coe z.f z.x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ _ z
  exact map_add (ZeroAtInftyContinuousMap.unitizationAddEquiv X ℂ) z.f z.g⟩

end GapUnblockJB1118.Proofs
