import GapGradedData.Article

/-! # Graded maps, polynomial laws and tensor powers -/

namespace GapGradedData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro R _ A f rfl
  exact fun _ _ h => h⟩

set_option maxHeartbeats 800000 in
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A B t _ ht
  let ga := t.1.2.2
  let gb := t.2.1.2.2
  refine ⟨0, 0, ?_⟩
  rw [ht]
  simp [GradedTensorProduct.tmul]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro R _ M f rfl
  change Function.Injective (PolynomialLaw.id (R := R) (M := M)).ground
  rw [PolynomialLaw.ground_id]
  exact Function.injective_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ x
  exact isMaximalIdealOf_univ.mpr ⟨x.asIdeal, x.isMaximal, rfl⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro R _ ⟨p, n, x⟩ hn i
  have h : n = 0 := Nat.cast_eq_zero.mp (show (n : ℝ) = 0 from hn)
  subst n
  exact Fin.elim0 i⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro N _ G _ x g rfl
  exact SemidirectProduct.inv_right x.2⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro R _ M _ _ n hn t ht hzero
  have h : 0 < t.1 := Nat.cast_pos.mp (show (0 : ℝ) < t.1 from ht.symm ▸ hn.2)
  refine ⟨fun _ => 0, ?_⟩
  rw [hzero]
  exact (PiTensorProduct.tprod R (s := fun _ : Fin t.1 => M)).map_coord_zero
    (m := fun _ => 0) ⟨0, h⟩ rfl⟩

end GapGradedData.Proofs
