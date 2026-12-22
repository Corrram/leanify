import GapUnblockJB1423.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1423.Proofs
open GapUnblockJB1423 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  exact (MeasurableEquiv.toLp z.p X).measurableSet_image.mpr z.h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact Set.preimage_image_eq _ (MeasurableEquiv.toLp z.p X).injective⟩

end GapUnblockJB1423.Proofs
