import GapRingStructures.Article

namespace GapRingStructures.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro R _ f x y rfl
  exact f.involution x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro R _ u v x y ⟨rfl, rfl⟩
  exact congrArg (· + u.val * v.val) (add_comm v.val u.val)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro M _ N _ f x rfl
  exact f.2.map_units ⟨f.1, Submonoid.mem_powers _⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro M _ N _ f x rfl
  exact f.2.map_addUnits ⟨f.1, AddSubmonoid.mem_multiples _⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro R _ A _ _ _ g a rfl
  exact g.isGroupLikeElem_val.counit_eq_one⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro R _ A _ _ _ a T h
  change T.1 = a at h
  subst a
  exact Coalgebra.sum_counit_smul T.2.2⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro R _ x
  let _ : Fact x.1.val.Prime := ⟨x.1.property.1⟩
  let _ : Fact (¬ IsUnit (x.1.val : R)) := ⟨x.1.property.2⟩
  exact PreTilt.coeff_pow_p x.2⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro M _ a b
  exact add_comm a b⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro K _ L _ _ f
  exact f.injective⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro R _ _ S x y h
  exact S.mul_mem h.1 h.2⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro R _ _ S x y h
  exact S.mul_mem h.1 h.2⟩

theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11
  intro R _ S _ _ V x _
  let _ := x.1.add
  let _ := x.1.modM
  exact zero_smul R x.2⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12
  rintro G _ X _ C ⟨c, q⟩ _ t _ g h rfl
  exact congrArg (Sigma.mk c) (mul_smul g h q).symm⟩

end GapRingStructures.Proofs
