import GapLieRootPairings.Article

namespace GapLieRootPairings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ L _ _ x
  let := x.1.property
  exact LieAlgebra.rootSpaceProduct_tmul K L x.1.val x.2.1 x.2.2.1 _ rfl x.2.2.2.1 x.2.2.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ L _ _ x
  let := x.1.property
  exact LieAlgebra.rootSpaceProduct_tmul K L x.1.val x.2.1 x.2.2.1 _ rfl x.2.2.2.1 x.2.2.2.2⟩

end GapLieRootPairings.Proofs
