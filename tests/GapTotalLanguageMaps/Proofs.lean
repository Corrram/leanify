import GapTotalLanguageMaps.Article

namespace GapTotalLanguageMaps.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,s,⟨f,h,k⟩⟩
  let _ := s
  exact FirstOrder.Language.PartialEquiv.toEquivOfEqTop_toEmbedding h k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,s,p⟩
  let _ := s
  exact p.subtype.injective⟩

end GapTotalLanguageMaps.Proofs
