import GapUnblockJB688.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB688.Proofs
open GapUnblockJB688 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  exact BoundedContinuousFunction.extend_apply z.i z.f z.g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z n hn
  exact BoundedContinuousFunction.extend_apply' hn z.f z.g⟩

end GapUnblockJB688.Proofs
