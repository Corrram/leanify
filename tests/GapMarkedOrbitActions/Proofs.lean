import GapMarkedOrbitActions.Article

namespace GapMarkedOrbitActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ b x _
  let d := x.1
  let _ := d.2.1
  exact congrArg (Sigma.mk d) ((MulAction.selfEquivSigmaOrbitsQuotientStabilizer' G d.1 d.2.2.property).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ b x _
  let d := x.1
  let _ := d.2.1
  exact congrArg (Sigma.mk d) ((MulAction.selfEquivSigmaOrbitsQuotientStabilizer' G d.1 d.2.2.property).apply_symm_apply x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ b x _ h
  let d := x.1
  let _ := d.2.1
  exact ((MulAction.selfEquivSigmaOrbitsQuotientStabilizer' G d.1 d.2.2.property).symm_apply_apply x.2).trans (h.trans (congrArg (fun y : d.1 => d.2.2.val (Quotient.mk'' y)) ((MulAction.selfEquivSigmaOrbitsQuotientStabilizer' G d.1 d.2.2.property).symm_apply_apply x.2).symm))⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ b x _
  let d := x.1
  let _ := d.2.1
  exact congrArg (Sigma.mk d) ((AddAction.selfEquivSigmaOrbitsQuotientStabilizer' G d.1 d.2.2.property).symm_apply_apply x.2)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro G _ b x _
  let d := x.1
  let _ := d.2.1
  exact congrArg (Sigma.mk d) ((AddAction.selfEquivSigmaOrbitsQuotientStabilizer' G d.1 d.2.2.property).apply_symm_apply x.2)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro G _ b x _ h
  let d := x.1
  let _ := d.2.1
  exact ((AddAction.selfEquivSigmaOrbitsQuotientStabilizer' G d.1 d.2.2.property).symm_apply_apply x.2).trans (h.trans (congrArg (fun y : d.1 => d.2.2.val (Quotient.mk'' y)) ((AddAction.selfEquivSigmaOrbitsQuotientStabilizer' G d.1 d.2.2.property).symm_apply_apply x.2).symm))⟩

end GapMarkedOrbitActions.Proofs
