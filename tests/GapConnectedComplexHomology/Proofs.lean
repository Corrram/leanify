import GapConnectedComplexHomology.Article

namespace GapConnectedComplexHomology.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,h,K,L,t,n,⟨w⟩,⟨r⟩,⟨s⟩⟩
  exact (t.homologyIsoPos n (n : ℤ) rfl).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,h,K,L,t,n,⟨w⟩,⟨r⟩,⟨s⟩⟩
  exact (t.homologyIsoNeg n (-((n+1 : ℕ) : ℤ)) rfl).inv_hom_id⟩

end GapConnectedComplexHomology.Proofs
