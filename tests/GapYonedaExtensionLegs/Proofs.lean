import GapYonedaExtensionLegs.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapYonedaExtensionLegs.Proofs
open GapYonedaExtensionLegs Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  exact (CategoryTheory.Presheaf.colimitOfRepresentable.{0} S.P).fac (CategoryTheory.Limits.Cocone.mk _ { app := fun x => CategoryTheory.Presheaf.compULiftYonedaIsoULiftYonedaCompLan.coconeApp.{0} S.p x.unop, naturality := by intro X Y f; exact (CategoryTheory.Presheaf.compULiftYonedaIsoULiftYonedaCompLan.coconeApp_naturality.{0} S.p f.unop).trans (CategoryTheory.Category.comp_id _).symm }) (Opposite.op S.x)⟩

end GapYonedaExtensionLegs.Proofs
