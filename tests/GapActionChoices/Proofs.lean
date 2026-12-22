import GapActionChoices.Article

namespace GapActionChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ X t
  exact t.mul_smul⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ X t
  exact t.add_vadd⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ X _ t a
  exact t.vadd_zero a⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro M _ X _ t a
  exact t.smul_zero a⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro M _ X _ t a
  exact t.smul_one a⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro M _ X _ t a
  exact t.smul_one a⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro M _ X _ t a
  exact t.smul_zero a⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro M X _ t a
  exact t.smul_zero a⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro M X _ t a
  exact t.smul_zero a⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro M _ X t y z
  exact ⟨t.sdiv y z,t.sdiv_smul' y z⟩⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro M _ X t y z
  exact ⟨t.vsub y z,t.vsub_vadd' y z⟩⟩

end GapActionChoices.Proofs
