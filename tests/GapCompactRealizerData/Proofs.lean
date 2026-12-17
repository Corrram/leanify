import GapCompactRealizerData.Article

namespace GapCompactRealizerData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ w
  exact (w.choose w.basis w.index w.proper w.inside).2.1⟩

end GapCompactRealizerData.Proofs
