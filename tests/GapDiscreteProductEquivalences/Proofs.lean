import GapDiscreteProductEquivalences.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDiscreteProductEquivalences.Proofs
open GapDiscreteProductEquivalences Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,K,⟨⟨x,y⟩⟩⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,K,⟨⟨x⟩,⟨y⟩⟩⟩
  rfl⟩

end GapDiscreteProductEquivalences.Proofs
