import GapOrdCatJC3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapOrdCatJC3.Proofs
open GapOrdCatJC3 Leanify.Types

-- a4isoBddLat
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X Y g M _ _ N _ _ f ⟨φ, rfl, h⟩; cases h
  refine ⟨fun _ => CategoryTheory.ConcreteCategory.bijective_of_isIso (BddLat.ofHom φ), fun h => ?_⟩
  let e : M ≃o N := ⟨Equiv.ofBijective φ h, by intro a b; change φ a ≤ φ b ↔ _; rw [← inf_eq_left, ← map_inf, h.1.eq_iff, inf_eq_left]⟩
  have k : BddLat.ofHom φ = (BddLat.Iso.mk (α := BddLat.of M) (β := BddLat.of N) e).hom := by ext; rfl
  rw [k]; infer_instance⟩

-- a4objBddLat
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X Y g M _ _ N _ _ f ⟨φ, rfl, h⟩; cases h; rfl⟩

-- a4isoBddDistLat
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro X Y g M _ _ N _ _ f ⟨φ, rfl, h⟩; cases h
  refine ⟨fun _ => CategoryTheory.ConcreteCategory.bijective_of_isIso (BddDistLat.ofHom φ), fun h => ?_⟩
  let e : M ≃o N := ⟨Equiv.ofBijective φ h, by intro a b; change φ a ≤ φ b ↔ _; rw [← inf_eq_left, ← map_inf, h.1.eq_iff, inf_eq_left]⟩
  have k : BddDistLat.ofHom φ = (BddDistLat.Iso.mk (α := BddDistLat.of M) (β := BddDistLat.of N) e).hom := by ext; rfl
  rw [k]; infer_instance⟩

-- a4objBddDistLat
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro X Y g M _ _ N _ _ f ⟨φ, rfl, h⟩; cases h; rfl⟩

-- a4isoBoolAlg
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X Y g M _ N _ f ⟨φ, rfl, h⟩; cases h
  refine ⟨fun _ => CategoryTheory.ConcreteCategory.bijective_of_isIso (BoolAlg.ofHom φ), fun h => ?_⟩
  let e : M ≃o N := ⟨Equiv.ofBijective φ h, by intro a b; change φ a ≤ φ b ↔ _; rw [← inf_eq_left, ← map_inf, h.1.eq_iff, inf_eq_left]⟩
  have k : BoolAlg.ofHom φ = (BoolAlg.Iso.mk (α := BoolAlg.of M) (β := BoolAlg.of N) e).hom := by ext; rfl
  rw [k]; infer_instance⟩

-- a4objBoolAlg
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro X Y g M _ N _ f ⟨φ, rfl, h⟩; cases h; rfl⟩

-- a4objSemilatSup
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro F M _ _ X rfl rfl; rfl⟩

-- a4objSemilatInf
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro F M _ _ X rfl rfl; rfl⟩

end GapOrdCatJC3.Proofs
