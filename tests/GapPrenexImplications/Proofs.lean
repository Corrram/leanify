import GapPrenexImplications.Article

namespace GapPrenexImplications.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,n,⟨φ,h⟩,⟨ψ,j⟩⟩
  exact BoundedFormula.isPrenex_toPrenexImp h j⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,n,⟨φ,h⟩,⟨ψ,j⟩⟩
  exact BoundedFormula.isPrenex_toPrenexImpRight h j⟩

end GapPrenexImplications.Proofs
