import GapAdjointWeightSpaces.Article

namespace GapAdjointWeightSpaces.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ _ x
  let d := x.1
  let _ := d.ring
  let _ := d.algebra
  let _ := d.finite
  let _ := d.nilp
  exact congrArg (Sigma.mk d) (LieModule.genWeightSpaceChain_neg d.L x.2.1 d.χ x.2.2.1 x.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ _ x
  rfl⟩

end GapAdjointWeightSpaces.Proofs
