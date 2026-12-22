import GapMultiforkPresentations.Article

namespace GapMultiforkPresentations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,I,x⟩
  exact (Multifork.isoOfι x).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,I,t,s,e,⟨h⟩⟩
  exact (Multifork.ext (t := t) (s := s) e h).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,J,I,t,h,s⟩
  rfl⟩

end GapMultiforkPresentations.Proofs
