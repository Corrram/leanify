import GapSymmetricPowerPoints.Article

namespace GapSymmetricPowerPoints.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X ⟨n, x⟩
  exact congrArg (Sigma.mk n : Sym X n → SymmetricPowerPoint X) (Sym.attach_map_coe x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X ⟨n, x⟩
  exact congrArg (Nat.cast : ℕ → ℝ) (Sym.append x x).property⟩

end GapSymmetricPowerPoints.Proofs
