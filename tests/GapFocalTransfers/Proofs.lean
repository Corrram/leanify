import GapFocalTransfers.Article

namespace GapFocalTransfers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ d
  let _ := d.property
  exact map_one (Subgroup.transferFocal d.val)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ d x _
  exact congrArg (Sigma.mk x.1) (inv_inv x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ d x
  let _ := d.property
  exact congrArg (Sigma.mk d) ((map_inv (Subgroup.transferFocal d.val) x).symm)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ d
  let _ := d.property
  exact map_zero (AddSubgroup.transferFocal d.val)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro G _ d x _
  exact congrArg (Sigma.mk x.1) (neg_neg x.2)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro G _ d x
  let _ := d.property
  exact congrArg (Sigma.mk d) ((map_neg (AddSubgroup.transferFocal d.val) x).symm)⟩

end GapFocalTransfers.Proofs
