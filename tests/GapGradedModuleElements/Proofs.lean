import GapGradedModuleElements.Article

namespace GapGradedModuleElements.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro I _ b x _ h
  let d := x.1
  let _ := d.addA
  let _ := d.addM
  let _ := d.shift
  let _ := d.mul
  let _ := d.act
  let _ := Classical.decEq I
  let _ := Classical.decEq d.J
  change x.2.2 = 0 at h
  change DirectSum.Gmodule.smulAddMonoidHom d.A d.M x.2.1 x.2.2 = 0
  rw [h, map_zero]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ a x _
  let d := x.1
  let _ := d.2.2
  exact congrArg (Sigma.mk d) ((GradedModule.linearEquiv d.2.1 d.2.1).symm_apply_apply x.2)⟩

end GapGradedModuleElements.Proofs
