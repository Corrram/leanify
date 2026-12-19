import GapSchemeCoverReconstruction.Article

namespace GapSchemeCoverReconstruction.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,U,i⟩
  exact U.ι_fromGlued i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,U⟩
  exact U.fromGlued_injective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨D,i,j⟩
  exact IsLimit.lift_self _⟩

end GapSchemeCoverReconstruction.Proofs
