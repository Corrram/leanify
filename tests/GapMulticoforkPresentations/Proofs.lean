import GapMulticoforkPresentations.Article

namespace GapMulticoforkPresentations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,I,x⟩
  exact (Multicofork.isoOfπ x).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,I,t,s,e,⟨h⟩⟩
  exact (Multicofork.ext (K := t) (K' := s) e h).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,J,I,t,h,s⟩
  rfl⟩

end GapMulticoforkPresentations.Proofs
