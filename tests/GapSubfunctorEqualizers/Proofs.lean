import GapSubfunctorEqualizers.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSubfunctorEqualizers.Proofs
open GapSubfunctorEqualizers Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact CategoryTheory.Subfunctor.equalizer.condition A.f A.g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact (inferInstance : CategoryTheory.Mono (CategoryTheory.Subfunctor.equalizer.ι A.f A.g))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A
  exact ⟨CategoryTheory.Subfunctor.equalizer.forkIsLimit A.f A.g⟩⟩

end GapSubfunctorEqualizers.Proofs
