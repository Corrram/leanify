import GapSplittingFieldFactors.Article

namespace GapSplittingFieldFactors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ L _ _ b x _
  let d := x.1
  let _ := d.2.1
  let _ := d.2.2.1
  let _ := d.2.2.2.property.1
  exact congrArg (Sigma.mk d) ((IntermediateField.algHomEquivAlgHomOfSplits (F := F) (K := d.1) L d.2.2.2.val d.2.2.2.property.2).apply_symm_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro F _ L _ _ b x _
  let d := x.1
  let _ := d.2.1
  let _ := d.2.2.1
  let _ := d.2.2.2.property.1
  exact congrArg (Sigma.mk d) ((normalClosure.algHomEquiv F d.1 L).apply_symm_apply x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro F _ L _ _ b x _ h
  let d := x.1
  let _ := d.2.1
  let _ := d.2.2.1
  let _ := d.2.2.2.property.1
  change Function.Surjective ((IntermediateField.algHomEquivAlgHomOfSplits (F := F) (K := d.1) L d.2.2.2.val d.2.2.2.property.2) ((IntermediateField.algHomEquivAlgHomOfSplits (F := F) (K := d.1) L d.2.2.2.val d.2.2.2.property.2).symm x.2))
  rw [Equiv.apply_symm_apply]
  exact h⟩

end GapSplittingFieldFactors.Proofs
