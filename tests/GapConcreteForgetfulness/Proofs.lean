import GapConcreteForgetfulness.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapConcreteForgetfulness.Proofs
open GapConcreteForgetfulness Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c u D d v F h
  obtain ⟨t, rfl⟩ := h
  exact (inferInstance : (CategoryTheory.forget₂ C D).Faithful)⟩

end GapConcreteForgetfulness.Proofs
