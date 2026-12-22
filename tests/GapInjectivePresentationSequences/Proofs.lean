import GapInjectivePresentationSequences.Article

namespace GapInjectivePresentationSequences.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,P⟩
  exact P.shortExact_shortComplex⟩

end GapInjectivePresentationSequences.Proofs
