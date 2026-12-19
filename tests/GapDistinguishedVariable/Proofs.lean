import GapDistinguishedVariable.Article

namespace GapDistinguishedVariable.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ X u
  exact (MvPolynomial.optionEquivLeft R X).symm_apply_apply u⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ X u h
  change u = MvPolynomial.X none at h
  subst u
  exact MvPolynomial.optionEquivLeft_X_none R X⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ X u
  exact (MvPolynomial.optionEquivRight R X).symm_apply_apply u⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ X u h
  change u = MvPolynomial.X none at h
  subst u
  exact MvPolynomial.optionEquivRight_X_none R X⟩

end GapDistinguishedVariable.Proofs
