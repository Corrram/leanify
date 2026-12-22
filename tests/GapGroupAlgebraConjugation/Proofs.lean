import GapGroupAlgebraConjugation.Article

namespace GapGroupAlgebraConjugation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, G, g, f, x⟩
  exact LinearMap.conjugate_apply f g x⟩

end GapGroupAlgebraConjugation.Proofs
