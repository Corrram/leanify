import GapUnblockJB1419.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1419.Proofs
open GapUnblockJB1419 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact (with_gaugeSeminormFamily (𝕜 := ℝ) (E := E)).continuous_seminorm z.S⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  simpa only [iInf_const] using SeminormFamily.filter_eq_iInf (fun _ : Unit => (gaugeSeminormFamily ℝ E z.S) : SeminormFamily ℝ E Unit)⟩

end GapUnblockJB1419.Proofs
