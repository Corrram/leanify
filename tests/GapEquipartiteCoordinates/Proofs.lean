import GapEquipartiteCoordinates.Article

namespace GapEquipartiteCoordinates.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,h,x⟩
  exact h.down.iso.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨r,t,x⟩
  exact (completeEquipartiteGraph.completeMultipartiteGraph (r := r) (t := t)).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨r,t,x⟩
  exact (completeEquipartiteGraph.turanGraph (r := r) (t := t)).symm_apply_apply x⟩

end GapEquipartiteCoordinates.Proofs
