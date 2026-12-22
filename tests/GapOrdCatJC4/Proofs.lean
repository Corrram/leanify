import GapOrdCatJC4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapOrdCatJC4.Proofs
open GapOrdCatJC4 Leanify.Types

-- a4isoHeytAlg
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X Y g M _ N _ f ⟨φ, rfl, h⟩; cases h
  refine ⟨fun _ => CategoryTheory.ConcreteCategory.bijective_of_isIso (HeytAlg.ofHom φ), fun h => ?_⟩
  let e : M ≃o N := ⟨Equiv.ofBijective φ h, by intro a b; change φ a ≤ φ b ↔ _; rw [← inf_eq_left, ← map_inf, h.1.eq_iff, inf_eq_left]⟩
  have k : HeytAlg.ofHom φ = (HeytAlg.Iso.mk (α := HeytAlg.of M) (β := HeytAlg.of N) e).hom := by ext; rfl
  rw [k]; infer_instance⟩

-- a4objHeytAlg
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X Y g M _ N _ f ⟨φ, rfl, h⟩; cases h; rfl⟩

-- a4isoFrm
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro X Y g M _ N _ f ⟨φ, rfl, h⟩; cases h
  refine ⟨fun _ => CategoryTheory.ConcreteCategory.bijective_of_isIso (Frm.ofHom φ), fun h => ?_⟩
  let e : M ≃o N := ⟨Equiv.ofBijective φ h, by intro a b; change φ a ≤ φ b ↔ _; rw [← inf_eq_left, ← map_inf, h.1.eq_iff, inf_eq_left]⟩
  have k : Frm.ofHom φ = (Frm.Iso.mk (α := Frm.of M) (β := Frm.of N) e).hom := by ext; rfl
  rw [k]; infer_instance⟩

-- a4objFrm
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro X Y g M _ N _ f ⟨φ, rfl, h⟩; cases h; rfl⟩

-- a4isoCompleteLat
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X Y g M _ N _ f ⟨φ, rfl, h⟩; cases h
  refine ⟨fun _ => CategoryTheory.ConcreteCategory.bijective_of_isIso (CategoryTheory.ConcreteCategory.ofHom (C := CompleteLat) (X := CompleteLat.of M) (Y := CompleteLat.of N) φ), fun h => ?_⟩
  let e : M ≃o N := ⟨Equiv.ofBijective φ h, by intro a b; change φ a ≤ φ b ↔ _; rw [← inf_eq_left, ← map_inf, h.1.eq_iff, inf_eq_left]⟩
  have k : CategoryTheory.ConcreteCategory.ofHom (C := CompleteLat) (X := CompleteLat.of M) (Y := CompleteLat.of N) φ = (CompleteLat.Iso.mk (α := CompleteLat.of M) (β := CompleteLat.of N) e).hom := by ext; rfl
  rw [k]; infer_instance⟩

-- a4objCompleteLat
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro X Y g M _ N _ f ⟨φ, rfl, h⟩; cases h; rfl⟩

end GapOrdCatJC4.Proofs
