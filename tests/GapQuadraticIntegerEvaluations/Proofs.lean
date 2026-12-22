import GapQuadraticIntegerEvaluations.Article

namespace GapQuadraticIntegerEvaluations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,d,x⟩
  exact (Zsqrtd.lift (R := R) (d := d)).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨d,x⟩
  exact Zsqrtd.ofInt_eq_intCast x⟩

end GapQuadraticIntegerEvaluations.Proofs
