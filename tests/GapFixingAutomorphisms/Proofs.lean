import GapFixingAutomorphisms.Article

namespace GapFixingAutomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ E _ _ d x _
  exact congrArg (Sigma.mk x.1) ((IntermediateField.fixingSubgroupEquiv x.1).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro F _ E _ _ d x _
  exact congrArg (Sigma.mk x.1) ((IntermediateField.fixingSubgroupEquiv x.1).apply_symm_apply x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro F _ E _ _ d x _ h
  exact (congrArg (IntermediateField.fixingSubgroupEquiv x.1) h).trans (map_one _)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro F _ E _ _ _ x
  exact congrArg (Sigma.mk x.1) ((IntermediateField.subgroupEquivAlgEquiv x.1).symm_apply_apply x.2)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro F _ E _ _ _ x
  exact congrArg (Sigma.mk x.1) ((IntermediateField.subgroupEquivAlgEquiv x.1).apply_symm_apply x.2)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro F _ E _ _ _ x h
  exact (congrArg (IntermediateField.subgroupEquivAlgEquiv x.1) h).trans (map_one _)⟩

end GapFixingAutomorphisms.Proofs
