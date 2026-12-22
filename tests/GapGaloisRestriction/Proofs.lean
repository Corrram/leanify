import GapGaloisRestriction.Article

namespace GapGaloisRestriction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, K, L, k, l, ak, kl, al, ⟨hf⟩, ⟨ht⟩, ⟨ha⟩, f⟩
  exact (galRestrict A K L (integralClosure A L)).symm_apply_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, K, L, k, l, ak, kl, al, ⟨hf⟩, ⟨ht⟩, ⟨ha⟩, f⟩
  exact (galRestrictHom A K L (integralClosure A L)).symm_apply_apply f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A, K, L, k, l, ak, kl, al, ⟨hf⟩, ⟨ht⟩, ⟨ha⟩, f⟩
  apply galLift_galRestrict'⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨A, K, L, k, l, ak, kl, al, ⟨hf⟩, ⟨ht⟩, ⟨ha⟩, f, x⟩
  apply galLiftEquiv_algebraMap_apply⟩

end GapGaloisRestriction.Proofs
