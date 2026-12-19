import GapRepresentationCohomologyModels.Article

namespace GapRepresentationCohomologyModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,A,n,f,⟨h⟩⟩
  exact groupCohomology.iCocycles_mk (A := A) f h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,A,n,P,x⟩
  exact CategoryTheory.Iso.hom_inv_id_apply (groupCohomologyIso A n P) x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,A,n,e,l,⟨h⟩,x⟩
  exact CategoryTheory.Iso.hom_inv_id_apply (groupCohomology.mapIso (A := A) (B := A) e l h n) x⟩

end GapRepresentationCohomologyModels.Proofs
