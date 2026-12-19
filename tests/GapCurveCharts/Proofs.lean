import GapCurveCharts.Article

namespace GapCurveCharts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨F, f, W, P⟩
  classical
  exact congrArg (fun Q => (⟨F, f, W, Q⟩ : ChartProjectivePoint)) ((WeierstrassCurve.Projective.Point.toAffineAddEquiv W).symm_apply_apply P)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨F, f, W, P⟩
  classical
  exact congrArg (fun Q => (⟨F, f, W, Q⟩ : ChartAffinePoint)) ((WeierstrassCurve.Projective.Point.toAffineAddEquiv W).apply_symm_apply P)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨F, f, W, P⟩
  classical
  exact congrArg (fun Q => (⟨F, f, W, Q⟩ : ChartJacobianPoint)) ((WeierstrassCurve.Jacobian.Point.toAffineAddEquiv W).symm_apply_apply P)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨F, f, W, P⟩
  classical
  exact congrArg (fun Q => (⟨F, f, W, Q⟩ : ChartAffinePoint)) ((WeierstrassCurve.Jacobian.Point.toAffineAddEquiv W).apply_symm_apply P)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨F, f, W, P, h⟩
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro ⟨F, f, W, P, h⟩
  rfl⟩

end GapCurveCharts.Proofs
