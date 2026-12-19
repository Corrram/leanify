import GapRegularFrobeniusMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRegularFrobeniusMaps.Proofs
open GapRegularFrobeniusMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let _ := S.h
  exact (inferInstance : CategoryTheory.IsRegularEpi (CategoryTheory.Regular.frobeniusMorphism S.f S.a S.b))⟩

end GapRegularFrobeniusMaps.Proofs
