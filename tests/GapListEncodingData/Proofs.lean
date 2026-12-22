import GapListEncodingData.Article

namespace GapListEncodingData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro x w rfl
  exact congrArg (Sigma.mk x.1) (x.1.encoding.decode_encode x.2)⟩

end GapListEncodingData.Proofs
