import GapSchreierGraphLabels.Article

namespace GapSchreierGraphLabels.Proofs
open Leanify.Types Quiver

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,V,a,S,u,x,e⟩
  let := g
  let := a
  exact (SchreierGraph.labellingStarEquiv u x).symm_apply_apply e⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,g,V,a,S,u,x,e⟩
  let := g
  let := a
  exact (SchreierGraph.labellingCostarEquiv u x).symm_apply_apply e⟩

end GapSchreierGraphLabels.Proofs
