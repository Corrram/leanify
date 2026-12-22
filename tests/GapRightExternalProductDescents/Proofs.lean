import GapRightExternalProductDescents.Article

namespace GapRightExternalProductDescents.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.MonoidalCategory.ExternalProduct
open scoped ExternalProduct

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,V,v,w,L,H,G,K,t,d,e,⟨h⟩,P⟩
  exact (isPointwiseLeftKanExtensionExtensionUnitRight G t K P (e,d)).desc_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,V,v,w,L,H,G,K,t,d,e,⟨h⟩,P⟩
  exact (isPointwiseLeftKanExtensionAtExtensionUnitRight G t K d P e).desc_self⟩

end GapRightExternalProductDescents.Proofs
