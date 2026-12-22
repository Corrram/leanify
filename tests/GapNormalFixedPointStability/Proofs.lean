import GapNormalFixedPointStability.Article

namespace GapNormalFixedPointStability.Proofs
open Leanify.Types
open Function

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,A,m,H,⟨h⟩,s,x⟩
  exact (fixedPointsSubMulOfNormal (H := H) (α := A)).smul_mem s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,g,A,m,H,⟨h⟩,s,x⟩
  exact (fixedPointsSubAddOfNormal (H := H) (α := A)).vadd_mem s⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,M,m,a,s,x⟩
  exact (Units.nonZeroSubMul R M).smul_mem s⟩

end GapNormalFixedPointStability.Proofs
