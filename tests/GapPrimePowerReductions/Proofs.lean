import GapPrimePowerReductions.Article

namespace GapPrimePowerReductions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p, h, n, x⟩
  let _ := h.down
  exact congrArg (fun r => (⟨⟨p,h.down.out⟩, n, r⟩ : PrimePowerResidue)) (PadicInt.cast_toZModPow n (n+1) (Nat.le_succ n) x)⟩

end GapPrimePowerReductions.Proofs
