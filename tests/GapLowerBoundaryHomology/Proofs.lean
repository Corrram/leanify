import GapLowerBoundaryHomology.Article

namespace GapLowerBoundaryHomology.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  let := x.a
  exact congrArg (fun y => (⟨(x.K.restriction x.e).X x.j, (x.K.truncGE' x.e).X x.j,y⟩ : Leanify.Types.ArrowsOf C)) (HomologicalComplex.restrictionToTruncGE'.f_eq_iso_hom_pOpcycles_iso_inv x.K x.e rfl x.h)⟩

end GapLowerBoundaryHomology.Proofs
