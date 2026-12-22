import GapCartesianYonedaTransport.Article

namespace GapCartesianYonedaTransport.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,h,X,Y,f⟩
  exact (yonedaRing.mapIso f).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,h,X,Y,f⟩
  exact (yonedaCommGrpGrp.mapIso f).hom_inv_id⟩

end GapCartesianYonedaTransport.Proofs
