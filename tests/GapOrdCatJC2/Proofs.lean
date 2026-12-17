import GapOrdCatJC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapOrdCatJC2.Proofs
open GapOrdCatJC2 Leanify.Types

-- a4isoLat
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X Y g M _ N _ f ⟨φ, rfl, h⟩; cases h
  refine ⟨fun _ => CategoryTheory.ConcreteCategory.bijective_of_isIso (Lat.ofHom φ), fun h => ?_⟩
  let e : M ≃o N := ⟨Equiv.ofBijective φ h, by intro a b; change φ a ≤ φ b ↔ _; rw [← inf_eq_left, ← map_inf, h.1.eq_iff, inf_eq_left]⟩
  have k : Lat.ofHom φ = (Lat.Iso.mk (α := Lat.of M) (β := Lat.of N) e).hom := by ext; rfl
  rw [k]; infer_instance⟩

-- a4objLat
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X Y g M _ N _ f ⟨φ, rfl, h⟩; cases h; rfl⟩

-- a4isoDistLat
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro X Y g M _ N _ f ⟨φ, rfl, h⟩; cases h
  refine ⟨fun _ => CategoryTheory.ConcreteCategory.bijective_of_isIso (DistLat.ofHom φ), fun h => ?_⟩
  let e : M ≃o N := ⟨Equiv.ofBijective φ h, by intro a b; change φ a ≤ φ b ↔ _; rw [← inf_eq_left, ← map_inf, h.1.eq_iff, inf_eq_left]⟩
  have k : DistLat.ofHom φ = (DistLat.Iso.mk (α := DistLat.of M) (β := DistLat.of N) e).hom := by ext; rfl
  rw [k]; infer_instance⟩

-- a4objDistLat
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro X Y g M _ N _ f ⟨φ, rfl, h⟩; cases h; rfl⟩

-- a4isoBddOrd
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X Y g M _ _ N _ _ f ⟨⟨φ, rfl, h⟩, _⟩; cases h; exact CategoryTheory.ConcreteCategory.bijective_of_isIso (BddOrd.ofHom φ)⟩

-- a4objBddOrd
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro X Y g M _ _ N _ _ f ⟨φ, rfl, h⟩; cases h; rfl⟩

end GapOrdCatJC2.Proofs
