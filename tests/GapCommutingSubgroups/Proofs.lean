import GapCommutingSubgroups.Article

namespace GapCommutingSubgroups.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ d x _
  let _ := Fintype.ofFinite x.1.1
  let _ := Classical.decEq x.1.1
  exact Subgroup.noncommPiCoprod_mulSingle (hcomm := x.1.2.property) x.2.1 x.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ d x _ h
  let _ := Fintype.ofFinite x.1.1
  exact (congrArg (Subgroup.noncommPiCoprod x.1.2.property) h).trans (map_one _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ d x _
  let _ := Fintype.ofFinite x.1.1
  let _ := Classical.decEq x.1.1
  exact AddSubgroup.noncommPiCoprod_single (hcomm := x.1.2.property) x.2.1 x.2.2⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro M _ d x _ h
  let _ := Fintype.ofFinite x.1.1
  exact (congrArg (AddSubgroup.noncommPiCoprod x.1.2.property) h).trans (map_zero _)⟩

end GapCommutingSubgroups.Proofs
