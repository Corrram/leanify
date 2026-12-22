import GapUnblockJB1875.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1875.Proofs
open GapUnblockJB1875 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact ((LinearIsometryEquiv.mk z.f z.h)).symm_apply_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact ((LinearIsometryEquiv.mk z.f z.h)).apply_symm_apply _⟩

end GapUnblockJB1875.Proofs
