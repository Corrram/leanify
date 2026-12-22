import GapUnblockJB812.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB812.Proofs
open GapUnblockJB812 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  classical
  exact CategoryTheory.ConcreteCategory.congr_hom (skyscraperPresheafStalkOfSpecializes (X := TopCat.of X) z.p ℝ z.hq).inv_hom_id z.a⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact CategoryTheory.Iso.hom_inv_id _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  classical
  exact (skyscraperPresheafStalkOfNotSpecializesIsTerminal (X := TopCat.of X) z.p ℝ z.hy).hom_ext _ _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ z
  classical
  exact (isTerminalSkyscraperSheafObjObjOfNotMem (X := TopCat.of X) (p₀ := z.p) (A := ℝ) (U := Opposite.op z.U) z.hU).hom_ext _ _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ z
  rfl⟩

end GapUnblockJB812.Proofs
