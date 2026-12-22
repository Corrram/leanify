import GapControlTranslationData.Article

namespace GapControlTranslationData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨S,M,⟨l,v,t⟩⟩
  rfl⟩

end GapControlTranslationData.Proofs
