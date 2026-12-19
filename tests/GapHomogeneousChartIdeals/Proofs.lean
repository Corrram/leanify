import GapHomogeneousChartIdeals.Article

namespace GapHomogeneousChartIdeals.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,g,n,f,h,q⟩
  let := g
  exact ProjIsoSpecTopComponent.FromSpec.carrier.zero_mem h.down (Nat.succ_pos n) q⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,g,n,f,h,q⟩
  let := g
  exact ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal.prime h.down (Nat.succ_pos n) q⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,A,g,n,f,h,q⟩
  let := g
  exact ProjIsoSpecTopComponent.FromSpec.carrier.relevant h.down (Nat.succ_pos n) q⟩

end GapHomogeneousChartIdeals.Proofs
