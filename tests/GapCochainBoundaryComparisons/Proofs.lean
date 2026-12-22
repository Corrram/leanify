import GapCochainBoundaryComparisons.Article

namespace GapCochainBoundaryComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  exact congrArg (fun y => (⟨_,_,y⟩ : Leanify.Types.ArrowsOf C)) (x.1.restrictionToTruncGE'_f_eq_iso_hom_pOpcycles_iso_inv (ComplexShape.embeddingUpIntGE x.2) (i := 0) rfl (by rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff]))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  exact congrArg (fun y => (⟨_,_,y⟩ : Leanify.Types.ArrowsOf C)) (x.1.restrictionToTruncGE'_f_eq_iso_hom_iso_inv (ComplexShape.embeddingUpIntGE x.2) (i := 1) rfl (by rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff]; decide))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ x
  rfl⟩

end GapCochainBoundaryComparisons.Proofs
