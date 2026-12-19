import GapSplitLieIdeals.Article

namespace GapSplitLieIdeals.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ _ L _ _ d
  let _ := d.property.1
  let _ := d.property.2.1
  let _ := d.property.2.2.1
  let _ := d.property.2.2.2
  exact (LieAlgebra.IsKilling.lieIdealOrderIso d.val).monotone⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ _ L _ _ b x _
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro K _ _ L _ _ b x _
  let d := x.1
  let _ := d.property.1
  let _ := d.property.2.1
  let _ := d.property.2.2.1
  let _ := d.property.2.2.2
  exact congrArg (Sigma.mk d) ((LieAlgebra.IsKilling.lieIdealOrderIso d.val).symm_apply_apply x.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro K _ _ L _ _ b x _
  let d := x.1
  let _ := d.property.1
  let _ := d.property.2.1
  let _ := d.property.2.2.1
  let _ := d.property.2.2.2
  rintro ⟨z,hz,he⟩
  have heq : z = ((LieAlgebra.IsKilling.cartanEquivDual d.val).symm x.2.val) := Subtype.ext he
  subst z
  exact LieAlgebra.IsKilling.root_apply_cartanEquivDual_symm_ne_zero x.2.property hz⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro K _ _ L _ _ b x _
  rfl⟩

end GapSplitLieIdeals.Proofs
