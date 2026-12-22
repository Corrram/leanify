import GapValuedAlgebras.Article

/-! # Graded localizations and completions -/

namespace GapValuedAlgebras.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro R _ d S _ p ⟨_, hs⟩
  change (p.2.1 : Set R) = S at hs
  subst S
  exact p.2.2.den_mem⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro R _ d S _ p _ u _ rfl
  let grading := p.1.2
  exact congrArg (fun x => (⟨p.1, p.2.1, x⟩ : GradedClassData R))
    (neg_neg (HomogeneousLocalization.mk p.2.2))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ d P _ u _ h
  let grading := u.1.2
  let prime := u.2.1.property
  exact IsUnit.neg h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ d x u _ h
  let grading := u.1.2
  exact IsUnit.neg h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro R _ _ x a rfl
  exact ValuativeRel.valuation_eq_zero_iff⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ v x
  exact congrArg (fun n : ℤ => (n : ℝ)) (map_neg_eq_map v.1 x)⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro K _ v u _ x h
  change UniformSpace.Completion.coeRingHom (WithAbs.toAbs u.1 (-x)) = -u.2
  rw [WithAbs.toAbs_neg, map_neg, h]⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro K _ G _ v _ u _ x h
  change UniformSpace.Completion.coeRingHom (WithVal.toVal u.1 (-x)) = -u.2
  rw [WithVal.toVal_neg, map_neg, h]⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro R _ _ _ K _ _ _ P _ _ u _ x h
  change algebraMap K (IsDedekindDomain.HeightOneSpectrum.adicCompletion K u.1) (-x) = -u.2
  rw [map_neg, h]⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  rintro R _ M _ _ I u _ v _ x ⟨rfl, rfl⟩
  rfl⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro R _ A _ _ p
  exact p.monic_f⟩

theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11
  intro K _ n _ p _
  exact p.2.monic⟩

end GapValuedAlgebras.Proofs
