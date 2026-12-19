import GapPolynomialSequences.Article

namespace GapPolynomialSequences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  exact (Polynomial.basisMonomials R).repr.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ x
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ x h
  exact (congrArg Polynomial.derivativeFinsupp h).trans (map_zero _)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ x f h
  change f = Polynomial.toFinsuppIso R at h
  subst f
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ x f h
  change f = Polynomial.toFinsuppIsoLinear R at h
  subst f
  rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro R _ x f h
  change f = Polynomial.toFinsuppIsoAlg R at h
  subst f
  rfl⟩

end GapPolynomialSequences.Proofs
