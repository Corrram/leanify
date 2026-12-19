import GapRepresentationTensorFamilies.Article

namespace GapRepresentationTensorFamilies.Proofs
open Leanify.Types

set_option maxHeartbeats 800000 in
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,A,B,I,d,x⟩
  exact CategoryTheory.Iso.inv_hom_id_apply (Rep.finsuppTensorLeft R G A B I) x⟩

set_option maxHeartbeats 800000 in
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,A,B,I,d,x⟩
  exact CategoryTheory.Iso.inv_hom_id_apply (Rep.finsuppTensorRight R G A B I) x⟩

set_option maxHeartbeats 800000 in
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,I,d,x⟩
  exact CategoryTheory.Iso.inv_hom_id_apply (Rep.leftRegularTensorTrivialIsoFree R G I) x⟩

end GapRepresentationTensorFamilies.Proofs
