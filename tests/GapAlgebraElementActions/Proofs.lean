import GapAlgebraElementActions.Article

namespace GapAlgebraElementActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ d x _
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ b x _
  let d := x.1
  let _ := d.action
  let _ := d.scalars
  exact congrArg (Sigma.mk d) ((AlgEquiv.autCongr (MulSemiringAction.toAlgEquiv R d.A d.g)).symm_apply_apply x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ b x _ h y hy
  let _ := x.1.action
  exact h.smul_mem x.1.g hy⟩

end GapAlgebraElementActions.Proofs
