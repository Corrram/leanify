import GapFunctionFactorizations.Article

namespace GapFunctionFactorizations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, Y, f, a, p⟩
  exact Function.Fiber.map_eq_image f a p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X, Y, Z, f, g, u, ⟨h⟩, p⟩
  exact Function.Coequalizer.desc_mk f g u h p⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X, Y, y, n⟩
  exact Function.OfArity.const_succ X y n⟩

end GapFunctionFactorizations.Proofs
