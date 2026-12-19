import GapExtendedLieActions.Article

namespace GapExtendedLieActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ L _ _ x
  exact congrArg (Sigma.mk x.2.1) (LieAlgebra.ExtendScalars.map_apply_tmul (f := x.2.2.1) (g := x.2.2.2.1) x.2.2.2.2.1 x.2.2.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ L _ _ x
  exact LieSubmodule.tmul_mem_baseChange_of_mem x.2.2.1 x.2.2.2.property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ L _ _ x
  exact lie_self x⟩

end GapExtendedLieActions.Proofs
