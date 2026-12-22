import GapUnblockJB773.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB773.Proofs
open GapUnblockJB773 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (mem_contMDiffFiberwiseLinear_iff ℝ ℝ _ _).mpr ⟨z.φ, z.U, z.h, z.a, z.b, rfl, fun _ _ => rfl⟩⟩

end GapUnblockJB773.Proofs
