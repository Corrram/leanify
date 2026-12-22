import GapCotangentExactness.Article

namespace GapCotangentExactness.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ P x _
  exact congrArg (Sigma.mk x.1) (x.1.cotangentEquiv.symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ P x _
  exact (Algebra.Extension.exact_cotangentComplex_toKaehler (P := x.1)).apply_apply_eq_zero x.2⟩

end GapCotangentExactness.Proofs
