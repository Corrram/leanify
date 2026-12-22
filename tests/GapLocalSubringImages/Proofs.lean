import GapLocalSubringImages.Article

namespace GapLocalSubringImages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,⟨n⟩,f,A,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,⟨n⟩,⟨l⟩,f,x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,A,U,h,x⟩
  change x ∈ U ↔ x ∈ A.toSubring
  rw [h.down]
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨K,k,A,P,⟨h⟩,x⟩
  exact (LocalSubring.ofPrimeEquiv A P).apply_symm_apply x⟩

end GapLocalSubringImages.Proofs
