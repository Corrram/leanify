import GapUnblockJB1260.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1260.Proofs
open GapUnblockJB1260 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.h
  dsimp only [Leanify.Types.JBIntervalTangentValueOf, Leanify.Types.JBIntervalTangentScalarOf]
  rw [map_smul]
  exact (congrArg (fun x : ℝ => z.r * x) (mfderiv_subtypeVal_Icc_one z.x)).trans (mul_one z.r)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  rfl⟩

end GapUnblockJB1260.Proofs
