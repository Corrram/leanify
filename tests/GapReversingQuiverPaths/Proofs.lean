import GapReversingQuiverPaths.Article

namespace GapReversingQuiverPaths.Proofs
open Leanify.Types Quiver

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,a,h,i,x⟩
  let := a
  let := h
  exact (starEquivCostar i).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,a,h,i,j,e⟩
  let := a
  let := h
  exact Path.reverse_reverse e⟩

end GapReversingQuiverPaths.Proofs
