import GapFormulaAssignments.Article

namespace GapFormulaAssignments.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,n,s,φ,v,xs⟩
  let _ := s
  exact BoundedFormula.realize_ex⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,n,k,s,φ,v,xs,m⟩
  let _ := s
  exact BoundedFormula.realize_liftAt (Nat.le_of_lt_succ m.isLt)⟩

end GapFormulaAssignments.Proofs
