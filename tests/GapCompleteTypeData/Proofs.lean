import GapCompleteTypeData.Article

namespace GapCompleteTypeData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro p T rfl
  exact p.2.2.isMaximal⟩

end GapCompleteTypeData.Proofs
