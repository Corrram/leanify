import GapMonoidHomTransport.Article

namespace GapMonoidHomTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro A _ b x _
  let d := x.1
  let _ := d.2.2.1
  let _ := d.2.2.2.1
  exact congrArg (Sigma.mk d) ((MulEquiv.monoidHomCongrLeft (N := A) d.2.2.2.2).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro A _ b x _
  let d := x.1
  let _ := d.2.2.1
  let _ := d.2.2.2.1
  exact congrArg (Sigma.mk d) ((MulEquiv.monoidHomCongrRight (M := A) d.2.2.2.2).symm_apply_apply x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro A _ b x _
  let d := x.1
  let _ := d.2.2.1
  let _ := d.2.2.2.1
  exact congrArg (Sigma.mk d) ((AddEquiv.addMonoidHomCongrLeft (N := A) d.2.2.2.2).symm_apply_apply x.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro A _ b x _
  let d := x.1
  let _ := d.2.2.1
  let _ := d.2.2.2.1
  exact congrArg (Sigma.mk d) ((AddEquiv.addMonoidHomCongrRight (M := A) d.2.2.2.2).symm_apply_apply x.2)⟩

end GapMonoidHomTransport.Proofs
