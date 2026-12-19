import GapQuiverPushMaps.Article

namespace GapQuiverPushMaps.Proofs
open Leanify.Types Quiver

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,W,T,a,b,s,F,t,h⟩
  let := a
  let := b
  exact Push.lift_comp s F t h.down⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,a,H⟩
  let := a
  exact wideSubquiverEquivSetTotal.symm_apply_apply H⟩

end GapQuiverPushMaps.Proofs
