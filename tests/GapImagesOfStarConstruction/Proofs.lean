import GapImagesOfStarConstruction.Article

namespace GapImagesOfStarConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ : Star D.A := Star.mk D.f
  let _ : InvolutiveStar D.A := InvolutiveStar.mk D.i
  let _ : StarAddMonoid D.A := StarAddMonoid.mk D.h
  change Star.star (Star.star D.y + D.z) = D.y + Star.star D.z
  rw [star_add, star_star]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.a
  let _ : Star D.A := Star.mk D.f
  let _ : InvolutiveStar D.A := InvolutiveStar.mk D.i
  let _ : StarMul D.A := StarMul.mk D.m
  let _ : StarRing D.A := StarRing.mk D.h
  change Star.star ((D.y + D.z) * D.y) = Star.star D.y * (Star.star D.y + Star.star D.z)
  rw [star_mul, star_add]⟩

end GapImagesOfStarConstruction.Proofs
