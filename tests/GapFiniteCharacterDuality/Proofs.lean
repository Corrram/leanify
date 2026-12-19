import GapFiniteCharacterDuality.Article

namespace GapFiniteCharacterDuality.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ _ d g
  let _ := d.property
  exact (CommGroup.monoidHomMonoidHomEquiv G d.val).apply_symm_apply g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ _ d x _ h
  let _ := x.1.property
  exact (congrArg (CommGroup.monoidHomMonoidHomEquiv G x.1.val) h).trans (map_one _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ _ d x _
  let _ := x.1.property
  exact congrArg (Sigma.mk x.1) ((CommGroup.subgroupOrderIsoSubgroupMonoidHom G x.1.val).symm_apply_apply x.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ _ d x _
  let _ := x.1.property
  exact congrArg (Sigma.mk x.1) (congrArg OrderDual.ofDual ((CommGroup.subgroupOrderIsoSubgroupMonoidHom G x.1.val).apply_symm_apply (OrderDual.toDual x.2)))⟩

end GapFiniteCharacterDuality.Proofs
