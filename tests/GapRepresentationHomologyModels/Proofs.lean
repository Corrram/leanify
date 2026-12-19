import GapRepresentationHomologyModels.Article

namespace GapRepresentationHomologyModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,A,n,d,P,x⟩
  exact CategoryTheory.Iso.hom_inv_id_apply (groupHomologyIso A n P) x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,A,n,B,P,x⟩
  exact CategoryTheory.Iso.hom_inv_id_apply (Rep.torIso A P n) x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,A,n,e,l,⟨h⟩,x⟩
  exact CategoryTheory.Iso.hom_inv_id_apply (groupHomology.mapIso (A := A) (B := A) e l h n) x⟩

end GapRepresentationHomologyModels.Proofs
