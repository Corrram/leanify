import GapGraphRegularityThresholds.Article

namespace GapGraphRegularityThresholds.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,d,G,a,s,P,e,r,h⟩
  let := d
  let := a
  exact P.sparsePairs_mono G h.down⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,d,G,a,s,P,e,r,h⟩
  let := d
  let := a
  exact P.nonUniforms_mono G h.down⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V,d,G,a,s,P,e,r⟩
  let := d
  let := a
  exact fun _ _ h => h.1⟩

end GapGraphRegularityThresholds.Proofs
