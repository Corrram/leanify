import GapFiniteFieldActions.Article

namespace GapFiniteFieldActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ d x
  let _ := d.2.val
  let _ := d.2.property.1
  let _ := Fintype.ofFinite d.1
  exact FixedPoints.minpoly.monic d.1 F x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro F _ d
  let _ := d.2.val
  exact (FixedPoints.subfield d.1 F).one_mem⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro F _ d x _
  let _ := x.1.2.val
  let _ := x.1.2.property.1
  let _ := x.1.2.property.2
  exact congrArg (Sigma.mk x.1) ((FixedPoints.toAlgAutMulEquiv x.1.1 F).apply_symm_apply x.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro F _ d x _
  let _ := x.1.2.val
  let _ := x.1.2.property.1
  let _ := x.1.2.property.2
  exact congrArg (Sigma.mk x.1) ((FixedPoints.toAlgHomEquiv x.1.1 F).apply_symm_apply x.2)⟩

end GapFiniteFieldActions.Proofs
