import GapInitialStackSizeData.Article

namespace GapInitialStackSizeData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨⟨m,w⟩,k⟩
  by_cases h : k = m.k₀
  · subst k
    simp [Turing.initList]
  · simp [Turing.initList, h]⟩

end GapInitialStackSizeData.Proofs
