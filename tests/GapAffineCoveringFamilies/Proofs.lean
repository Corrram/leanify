import GapAffineCoveringFamilies.Article

namespace GapAffineCoveringFamilies.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨S,R,f,h⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X
  exact X.affineOneHypercover.mem₀⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,E⟩
  exact Scheme.qcCoverFamily.iff_shrink⟩

end GapAffineCoveringFamilies.Proofs
