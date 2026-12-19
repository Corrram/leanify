import GapUnblockJB1478.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1478.Proofs
open GapUnblockJB1478 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact ContinuousMap.liftCover_coe' (hF := z.h) (hA := z.cover) (hs := z.hs) z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact ContinuousMap.liftCover_restrict' (hF := z.h) (hA := z.cover)⟩

end GapUnblockJB1478.Proofs
