import GapFormulaWeakening.Article

namespace GapFormulaWeakening.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,k,m,n,⟨φ,h,j⟩⟩
  exact BoundedFormula.castLE_castLE h j φ⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,n,φ⟩
  exact BoundedFormula.mapTermRel_id_id_id φ⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,k,n,φ,ψ,g⟩
  exact BoundedFormula.relabel_imp g φ ψ⟩

end GapFormulaWeakening.Proofs
