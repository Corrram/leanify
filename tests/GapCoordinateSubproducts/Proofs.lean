import GapCoordinateSubproducts.Article

namespace GapCoordinateSubproducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x h
  exact (Subgroup.pi x.2.2.1 x.2.2.2.1).mul_mem h h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x h
  exact (AddSubgroup.pi x.2.2.1 x.2.2.2.1).add_mem h h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro x h
  exact (Submonoid.pi x.2.2.1 x.2.2.2.1).mul_mem h h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro x h
  exact (AddSubmonoid.pi x.2.2.1 x.2.2.2.1).add_mem h h⟩

end GapCoordinateSubproducts.Proofs
