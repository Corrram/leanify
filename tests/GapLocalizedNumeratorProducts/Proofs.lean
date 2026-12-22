import GapLocalizedNumeratorProducts.Article

namespace GapLocalizedNumeratorProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.a
  let := D.b
  exact congrArg (Sigma.mk D) (map_mul (LocalizedModule.numeratorRingHom (S := D.S) (A := D.A)) D.x D.y).symm⟩

end GapLocalizedNumeratorProducts.Proofs
