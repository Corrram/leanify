import GapAffineBasisCharts.Article

namespace GapAffineBasisCharts.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,i⟩
  exact X.affineBasisCover_obj i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X
  exact X.openCover_affineOpenCover⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,x⟩
  exact (Scheme.affineBasisCoverOfAffine R).covers x⟩

end GapAffineBasisCharts.Proofs
