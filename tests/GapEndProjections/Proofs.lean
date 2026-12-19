import GapEndProjections.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapEndProjections.Proofs
open GapEndProjections Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A h
  refine ⟨h, ?_⟩
  intro _ X f g k
  exact CategoryTheory.Limits.end_.hom_ext k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A h
  refine ⟨h, ?_⟩
  intro _ X f g k
  exact CategoryTheory.Limits.coend.hom_ext k⟩

end GapEndProjections.Proofs
