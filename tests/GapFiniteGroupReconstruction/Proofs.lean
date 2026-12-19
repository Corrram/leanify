import GapFiniteGroupReconstruction.Article

namespace GapFiniteGroupReconstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,t,x⟩
  exact (TannakaDuality.FiniteGroup.equiv R G).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,t,x,y⟩
  exact map_mul (TannakaDuality.FiniteGroup.equivHom R G) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,t,f,x,y⟩
  exact map_mul (TannakaDuality.FiniteGroup.algHomOfRightFDRepComp f) x y⟩

end GapFiniteGroupReconstruction.Proofs
