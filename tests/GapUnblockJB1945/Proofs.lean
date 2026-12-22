import GapUnblockJB1945.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1945.Proofs
open GapUnblockJB1945 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact (LinearIsometry.postcomp (σ₁₂ := RingHom.id ℝ) z.g).norm_map _⟩

end GapUnblockJB1945.Proofs
