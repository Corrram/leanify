import GapSubgraphData.Article

namespace GapSubgraphData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X C A B x hA hB hx hb
  obtain ⟨hn,_⟩ := (hA x).mp hx
  exact hn ((hB x).mp hb)⟩

end GapSubgraphData.Proofs
