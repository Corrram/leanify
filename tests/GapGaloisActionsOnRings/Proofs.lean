import GapGaloisActionsOnRings.Article

namespace GapGaloisActionsOnRings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, a, G, g, Q, ⟨c⟩, ⟨f⟩, ⟨i⟩, ⟨p⟩, ⟨t⟩⟩
  exact IsArithFrobAt.arithFrobAt R G Q⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, G, H, g, k, I, e, ⟨h⟩, m⟩
  exact (Ideal.inertiaEquiv I e h).symm_apply_apply m⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨G, R, S, B, r, s, g, ⟨u⟩, ⟨v⟩, ⟨w⟩, ⟨t⟩, x⟩
  exact (IsGaloisGroup.ringEquiv G R S B).symm_apply_apply x⟩

end GapGaloisActionsOnRings.Proofs
