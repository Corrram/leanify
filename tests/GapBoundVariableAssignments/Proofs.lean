import GapBoundVariableAssignments.Article

namespace GapBoundVariableAssignments.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,n,s,φ,v⟩
  let _ := s
  exact BoundedFormula.realize_toFormula φ v⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,n,s,t,u,v,xs⟩
  rfl⟩

end GapBoundVariableAssignments.Proofs
