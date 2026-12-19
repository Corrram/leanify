import GapUnblockJB1427.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1427.Proofs
open GapUnblockJB1427 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.nr
  let _ := z.na
  let _ := z.cs
  let _ := z.ms
  exact (ContinuousLinearEquiv.toCompactConvergenceCLM (RingHom.id ℝ) z.A ℝ).symm_apply_apply _⟩

end GapUnblockJB1427.Proofs
