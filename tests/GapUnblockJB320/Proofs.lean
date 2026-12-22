import GapUnblockJB320.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB320.Proofs
open GapUnblockJB320 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro ⟨n,i⟩
  exact congrArg (Sigma.mk n) ((Affine.Simplex.PointsWithCircumcenterIndex.proxyTypeEquiv n).apply_symm_apply i)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro ⟨n,c⟩
  exact congrArg (Sigma.mk n) ((Affine.Simplex.PointsWithCircumcenterIndex.proxyTypeEquiv n).symm_apply_apply c)⟩

end GapUnblockJB320.Proofs
