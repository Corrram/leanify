import GapGraphRegularityRefinement.Article

namespace GapGraphRegularityRefinement.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,v,d,P,h,G,a,e⟩
  let := v
  let := d
  let := a
  exact SzemerediRegularity.increment_isEquipartition h.down G e⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,v,d,P,h,G,a,e,U⟩
  let := v
  let := d
  let := a
  intro s hs
  exact SzemerediRegularity.card_eq_of_mem_parts_chunk hs⟩

end GapGraphRegularityRefinement.Proofs
