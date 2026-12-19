import GapGroupFiberTransport.Article

namespace GapGroupFiberTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ b x _
  let d := x.1
  exact congrArg (Sigma.mk d) ((d.2.1.fiberEquiv d.2.2.1 d.2.2.2).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ b x _
  let d := x.1
  exact congrArg (Sigma.mk d) ((d.2.1.fiberEquivKer d.2.2.1).symm_apply_apply x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ b x _ h
  let d := x.1
  change x.2.val = d.2.2.1 at h
  change d.2.2.2 * (d.2.2.1⁻¹ * x.2.val) = d.2.2.2
  simp [h]⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro M _ b x _
  let d := x.1
  exact congrArg (Sigma.mk d) ((d.2.1.fiberEquiv d.2.2.1 d.2.2.2).symm_apply_apply x.2)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro M _ b x _
  let d := x.1
  exact congrArg (Sigma.mk d) ((d.2.1.fiberEquivKer d.2.2.1).symm_apply_apply x.2)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro M _ b x _ h
  let d := x.1
  change x.2.val = d.2.2.1 at h
  change d.2.2.2 + (-d.2.2.1 + x.2.val) = d.2.2.2
  simp [h]⟩

end GapGroupFiberTransport.Proofs
