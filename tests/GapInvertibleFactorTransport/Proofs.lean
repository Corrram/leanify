import GapInvertibleFactorTransport.Article

namespace GapInvertibleFactorTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ x
  exact congrArg (Sigma.mk x) (Subsingleton.elim _ _)⟩

end GapInvertibleFactorTransport.Proofs
