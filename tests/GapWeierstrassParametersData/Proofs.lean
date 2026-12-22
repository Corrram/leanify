import GapWeierstrassParametersData.Article

namespace GapWeierstrassParametersData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ C
  exact isUnitIn_univ.mpr C.u.isUnit⟩

theorem proof1 : obligation1 := ⟨by
  unfold meaningful1
  intros
  rename_i h
  exact isUnitIn_univ.mp h, by
  unfold claim1
  rintro R _ u r s t C _ rfl
  rfl⟩

theorem proof2 : obligation2 := ⟨by
  unfold meaningful2
  intros
  rename_i h
  exact isUnitIn_univ.mp h, by
  unfold claim2
  rintro R _ u r s t C _ rfl
  rfl⟩

theorem proof3 : obligation3 := ⟨by
  unfold meaningful3
  intros
  rename_i h
  exact isUnitIn_univ.mp h, by
  unfold claim3
  rintro R _ u r s t C _ rfl
  rfl⟩

end GapWeierstrassParametersData.Proofs
