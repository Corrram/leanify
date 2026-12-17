import GapUnblockJA76.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA76.Proofs
open GapUnblockJA76 Leanify.Types

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem bracket {R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x y : L) :
    UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R y - UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x =
      UniversalEnvelopingAlgebra.ι R ⁅x, y⁆ := ((UniversalEnvelopingAlgebra.ι R).map_lie x y).symm

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro R _ L _ _ _ _ x y ⟨rfl, rfl⟩; exact bracket x y⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro R _ L _ _ _ _ x y h ⟨rfl, rfl⟩; exact sub_eq_zero.1 ((bracket x y).trans ((congrArg _ h).trans (map_zero _)))⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro R _ L _ _ A _ _ f hf x u h _; exact ⟨hf.mk' f, rfl, h⟩, by
  unfold claim2; rintro R _ L _ _ A _ _ f hf x _ h rfl
  have t : ∃ φ : L →ₗ[R] A, ⇑φ = f ∧ ∀ x y : L, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x := ⟨hf.mk' f, rfl, h⟩
  exact (dite_eq_left t).trans ((JAUnivEnvExtend_of _ _ x).trans (congrFun t.choose_spec.1 x))⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro R _ L _ _ A _ _ f hf _ _ _ _ h; exact ⟨⟨⟨hf.mk' f, rfl, h⟩, fun _ => ⟨hf.mk' f, rfl, h⟩⟩, fun _ => ⟨hf.mk' f, rfl, h⟩⟩, by
  unfold claim3; rintro R _ L _ _ A _ _ f hf u v a b h ⟨ha, hb⟩
  have t : ∃ φ : L →ₗ[R] A, ⇑φ = f ∧ ∀ x y : L, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x := ⟨hf.mk' f, rfl, h⟩
  rw [ha.trans (dite_eq_left t), hb.trans (dite_eq_left t)]; exact (dite_eq_left t).trans (map_mul _ u v)⟩

end GapUnblockJA76.Proofs
