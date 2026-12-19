import GapFreeRelationAtoms.Article

namespace GapFreeRelationAtoms.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,k,s,r,t,v⟩
  let _ := s
  exact Formula.realize_rel⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,s,r,t,v⟩
  let _ := s
  exact Formula.realize_rel₁⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,s,r,t,u,v⟩
  let _ := s
  exact Formula.realize_rel₂⟩

end GapFreeRelationAtoms.Proofs
