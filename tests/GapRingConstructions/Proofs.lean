import GapRingConstructions.Article

/-! # Residue fields, fibers and extensions -/

namespace GapRingConstructions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro R _ I u _ x ⟨hx, h⟩
  refine ⟨u.1.neg_mem hx, ?_⟩
  change u.1.toCotangent (-(⟨x, hx⟩ : u.1)) = -u.2
  rw [map_neg, h]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ P _ u hu x hx
  let prime := u.1.property
  have h : u.1.val = P := SetLike.coe_injective hu
  change u.2 = 0 ↔ x ∈ P
  rw [← h, ← hx]
  exact Ideal.algebraMap_residueField_eq_zero⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ x u hu hx
  change u.1 = x at hu
  subst x
  rw [← hx]
  exact IsLocalization.Away.algebraMap_isUnit _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ M _ _ P _ u _ x hx
  let prime := u.1.property
  change TensorProduct.tmul R (1 : u.1.val.ResidueField) (-x) = -u.2
  rw [TensorProduct.tmul_neg, hx]⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ M _ _ r u _ x hx
  exact congrArg Neg.neg hx⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro K _ V _ _ i j h
  exact (Module.Free.chooseBasis K V).injective h⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro K _ f ⟨p, g⟩ _
  exact congrArg (Sigma.mk p) (inv_inv g)⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro R _ A _ _ p f _ ⟨q, x⟩ h rfl
  change q = p at h
  subst q
  refine ⟨x, rfl, ?_⟩
  change (⟨p, Algebra.Extension.Cotangent.map (.id p) x⟩ : ExtensionCotangentData R A) = ⟨p, x⟩
  rw [Algebra.Extension.Cotangent.map_id]
  rfl⟩

end GapRingConstructions.Proofs
