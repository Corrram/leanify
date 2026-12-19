import GapDerivationTransport.Article

namespace GapDerivationTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, d, x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, B, h, d⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A, e, d⟩
  exact (LinearEquiv.compDer e).symm_apply_apply d⟩

end GapDerivationTransport.Proofs
