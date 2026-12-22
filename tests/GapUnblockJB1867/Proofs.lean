import GapUnblockJB1867.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1867.Proofs
open GapUnblockJB1867 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact ((Homeomorph.mk z.f z.h z.i)).symm_apply_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact ((Homeomorph.mk z.f z.h z.i)).apply_symm_apply _⟩

end GapUnblockJB1867.Proofs
