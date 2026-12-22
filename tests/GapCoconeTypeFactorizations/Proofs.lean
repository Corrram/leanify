import GapCoconeTypeFactorizations.Article

namespace GapCoconeTypeFactorizations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,j,F,a,⟨h⟩,d,k⟩
  exact (h.isColimitCore).fac d k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,j,F,a,h,d,k⟩
  exact (h.down).fac d k⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨J,j,F,a,h,d,k⟩
  exact (h.precompose (G := F) (fun _ => Equiv.refl _) (fun _ => rfl)).fac d k⟩

end GapCoconeTypeFactorizations.Proofs
