import GapSubquotientMaps.Article

namespace GapSubquotientMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ d x _
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ d x _ h
  let _ := x.1.property.2.2.1
  let _ := x.1.property.2.2.2
  exact (congrArg (QuotientGroup.quotientMapSubgroupOfOfLe x.1.property.1 x.1.property.2.1) h).trans (map_one _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ d x _
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ d x _ h
  let _ := x.1.property.2.2.1
  let _ := x.1.property.2.2.2
  exact (congrArg (QuotientAddGroup.quotientMapAddSubgroupOfOfLe x.1.property.1 x.1.property.2.1) h).trans (map_zero _)⟩

end GapSubquotientMaps.Proofs
