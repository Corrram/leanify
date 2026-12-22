import GapMonicSpecialization.Article

namespace GapMonicSpecialization.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  exact Polynomial.monic_freeMonic R x.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x
  exact congrArg (Sigma.mk x.1) ((MvPolynomial.mapEquivMonic R R x.1).symm_apply_apply x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ x
  exact congrArg (Sigma.mk x.1) ((MvPolynomial.mapEquivMonic R R x.1).apply_symm_apply x.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ x
  exact x.2.monic⟩

end GapMonicSpecialization.Proofs
