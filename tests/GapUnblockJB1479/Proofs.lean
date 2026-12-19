import GapUnblockJB1479.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1479.Proofs
open GapUnblockJB1479 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact (ContinuousMap.liftCover' z.A z.f z.h z.cover).continuous⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact fun _ _ => ContinuousMap.liftCover_restrict' (hF := z.h) (hA := z.cover)⟩

end GapUnblockJB1479.Proofs
