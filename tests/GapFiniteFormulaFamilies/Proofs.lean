import GapFiniteFormulaFamilies.Article

namespace GapFiniteFormulaFamilies.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,k,n,s,f,v,xs⟩
  let _ := s
  exact ⟨BoundedFormula.realize_iInf, BoundedFormula.realize_iSup⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,k,s,f,v⟩
  let _ := s
  exact ⟨Formula.realize_iInf, Formula.realize_iSup⟩⟩

end GapFiniteFormulaFamilies.Proofs
