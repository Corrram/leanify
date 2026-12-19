import GapHomogeneousChartCorrespondence.Article

namespace GapHomogeneousChartCorrespondence.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,g,n,f,h,q⟩
  let := g
  exact ProjIsoSpecTopComponent.toSpec_fromSpec A h.down (Nat.succ_pos n) q⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,g,n,f,h,q⟩
  let := g
  exact ProjIsoSpecTopComponent.fromSpec_toSpec A h.down (Nat.succ_pos n) q⟩

end GapHomogeneousChartCorrespondence.Proofs
