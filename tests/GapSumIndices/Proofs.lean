import GapSumIndices.Article

namespace GapSumIndices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ d x _
  exact congrArg (Sigma.mk x.1) ((DirectSum.lequivProdDirectSum R (α := fun i => ↥(x.1.2 i))).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ d x _ h
  exact (congrArg (DirectSum.lequivProdDirectSum R (α := fun i => ↥(x.1.2 i))) h).trans (map_zero _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ d x _
  exact congrArg (Sigma.mk x.1) ((DirectSum.lequivCongrLeft R (M := fun i => ↥(x.1.2.2.2 i)) x.1.2.2.1).symm_apply_apply x.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ d x _ h
  exact (congrArg (DirectSum.lequivCongrLeft R (M := fun i => ↥(x.1.2.2.2 i)) x.1.2.2.1) h).trans (map_zero _)⟩

end GapSumIndices.Proofs
