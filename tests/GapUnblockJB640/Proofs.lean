import GapUnblockJB640.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB640.Proofs
open GapUnblockJB640 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ z.K) (Finset.mem_Iic.mpr (le_refl z.n))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact (Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ z.K) (Finset.mem_Iic.mpr (le_refl z.n))) z.f⟩

end GapUnblockJB640.Proofs
