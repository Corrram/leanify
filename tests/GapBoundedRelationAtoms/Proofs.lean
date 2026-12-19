import GapBoundedRelationAtoms.Article

namespace GapBoundedRelationAtoms.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,k,n,s,r,t,v,xs⟩
  let _ := s
  exact BoundedFormula.realize_rel⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,n,s,r,t,v,xs⟩
  let _ := s
  exact BoundedFormula.realize_rel₁⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,n,s,r,t,u,v,xs⟩
  let _ := s
  exact BoundedFormula.realize_rel₂⟩

end GapBoundedRelationAtoms.Proofs
