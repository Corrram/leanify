import GapSubobjectRestrictionChains.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSubobjectRestrictionChains.Proofs
open GapSubobjectRestrictionChains Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h S
  exact congrArg (Sigma.mk S.X) (CategoryTheory.ConcreteCategory.congr_hom ((CategoryTheory.Subobject.functor C).map_comp S.g.op S.f.op) S.A)⟩

end GapSubobjectRestrictionChains.Proofs
