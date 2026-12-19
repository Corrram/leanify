import GapFactorizationCoefficients.Article

namespace GapFactorizationCoefficients.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ d x _
  exact congrArg (Sigma.mk x.1) (DFunLike.congr_fun (Polynomial.UniversalFactorizationRing.fromTensor_comp_universalFactorizationMap x.1.m x.1.k rfl x.1.p) x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ d x _ h
  exact (congrArg (MvPolynomial.universalFactorizationMap R (x.1.m+x.1.k) x.1.m x.1.k rfl) h).trans (map_zero _)⟩

end GapFactorizationCoefficients.Proofs
