import GapMapsFromGlobalSections.Article

namespace GapMapsFromGlobalSections.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,g,X,f,h,x⟩
  let := g
  exact (Proj.openCoverOfMapIrrelevantEqTop A f h.down).covers x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,g,X,f,h,n,r,k⟩
  let := g
  exact Proj.fromOfGlobalSections_resLE A f h.down (Nat.succ_pos n) k⟩

end GapMapsFromGlobalSections.Proofs
