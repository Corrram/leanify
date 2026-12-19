import GapUnblockJB713.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB713.Proofs
open GapUnblockJB713 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ z
  exact LinearMap.BilinForm.toDual_def z.h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ z
  exact coevaluation_apply_one K (Fin z.n → K)⟩

end GapUnblockJB713.Proofs
