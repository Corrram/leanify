import GapConeReindexing.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapConeReindexing.Proofs
open GapConeReindexing Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A h
  have t : CategoryTheory.Functor.Initial A.2.2.2.1 := h
  exact (CategoryTheory.Functor.Initial.isLimitWhiskerEquiv A.2.2.2.1 A.2.2.2.2).symm.nonempty_congr⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A h
  have t : CategoryTheory.Functor.Final A.2.2.2.1 := h
  exact (CategoryTheory.Functor.Final.isColimitWhiskerEquiv A.2.2.2.1 A.2.2.2.2).symm.nonempty_congr⟩

end GapConeReindexing.Proofs
