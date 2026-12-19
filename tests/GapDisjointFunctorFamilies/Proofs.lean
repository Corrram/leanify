import GapDisjointFunctorFamilies.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDisjointFunctorFamilies.Proofs
open GapDisjointFunctorFamilies Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A h
  exact ⟨CategoryTheory.Sigma.descUniq A.2.2.1 A.2.2.2 (fun i => (h i).some)⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A h i
  obtain ⟨e⟩ := h
  exact ⟨(CategoryTheory.Functor.isoWhiskerLeft (CategoryTheory.Sigma.incl i) e).trans (CategoryTheory.Sigma.inclDesc A.2.2.1 i)⟩⟩

end GapDisjointFunctorFamilies.Proofs
