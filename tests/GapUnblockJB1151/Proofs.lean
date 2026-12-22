import GapUnblockJB1151.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1151.Proofs
open GapUnblockJB1151 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact Projectivization.submodule_mk'' z.L z.dim⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact Projectivization.mk''_submodule (Projectivization.mk' ℝ z.x)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  exact (Projectivization.equivSubmodule ℝ E).symm_apply_apply (Projectivization.mk' ℝ z.x)⟩

end GapUnblockJB1151.Proofs
