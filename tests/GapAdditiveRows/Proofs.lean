import GapAdditiveRows.Article

namespace GapAdditiveRows.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ d x _
  let _ := Classical.decEq x.1.1
  exact congrArg (Sigma.mk x.1) ((DirectSum.sigmaCurryEquiv (δ := fun i j => ↥(x.1.2.2 i j))).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ d x _
  let _ := Classical.decEq x.1.1
  exact congrArg (Sigma.mk x.1) ((DirectSum.sigmaCurryEquiv (δ := fun i j => ↥(x.1.2.2 i j))).apply_symm_apply x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ d x _
  let _ := Classical.decEq x.1.1
  intro h
  exact (congrArg (DirectSum.sigmaCurryEquiv (δ := fun i j => ↥(x.1.2.2 i j))) h).trans (map_zero _)⟩

end GapAdditiveRows.Proofs
