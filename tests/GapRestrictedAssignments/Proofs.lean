import GapRestrictedAssignments.Article

namespace GapRestrictedAssignments.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,s,t,v⟩
  let _ := s
  exact Term.realize_restrictVar v (fun _ => rfl)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,s,t,v,w⟩
  let _ := s
  exact Term.realize_restrictVarLeft v (fun _ => rfl)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,n,s,φ,v,xs⟩
  let _ := s
  exact BoundedFormula.realize_restrictFreeVar v (fun _ => rfl)⟩

end GapRestrictedAssignments.Proofs
