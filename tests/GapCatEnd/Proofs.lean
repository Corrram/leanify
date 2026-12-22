import GapCatEnd.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatEnd.Proofs
open GapCatEnd Leanify.Types CategoryTheory

section
variable {C : Type} [Leanify.Types.SmallCategory C]

theorem autUnit (a : JFCatAutOf C) : JFCatEndUnitOf (JFAutEndOf a) :=
  ((CategoryTheory.Aut.unitsEndEquivAut a.1).symm a.2).isUnit

theorem endIso (f : JFCatEndOf C) : JFCatEndUnitOf f ↔ IsIso (JFCatEndMapOf f) :=
  CategoryTheory.isUnit_iff_isIso f.2


end


theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ X f hf a ha h
  subst f
  exact autUnit a⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply endIso⟩

end GapCatEnd.Proofs
