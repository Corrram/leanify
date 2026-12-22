import GapIteratedPointStabilizers.Article

namespace GapIteratedPointStabilizers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ b x _ h
  let d := x.1
  let _ := d.2.1
  exact (congrArg (SubMulAction.fixingSubgroup_union_to_fixingSubgroup_of_fixingSubgroup (M := G) (s := d.2.2.1) (t := d.2.2.2)) h).trans (map_one _)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ b x _ h
  let d := x.1
  let _ := d.2.1
  exact (congrArg (SubMulAction.fixingSubgroupInsertEquiv d.2.2.1 d.2.2.2) h).trans (map_one _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ b x _
  let d := x.1
  let _ := d.2.1
  exact congrArg (Sigma.mk d) ((SubMulAction.fixingSubgroupInsertEquiv d.2.2.1 d.2.2.2).symm_apply_apply x.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ b x _ h
  let d := x.1
  let _ := d.2.1
  exact (congrArg (SubAddAction.fixingAddSubgroup_union_to_fixingAddSubgroup_of_fixingAddSubgroup (M := G) (s := d.2.2.1) (t := d.2.2.2)) h).trans (map_zero _)⟩

end GapIteratedPointStabilizers.Proofs
