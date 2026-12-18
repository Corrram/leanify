import GapNotationSizeData.Article

namespace GapNotationSizeData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro a
  exact_mod_cast (OrdinalNodeCounts a).property⟩

end GapNotationSizeData.Proofs
