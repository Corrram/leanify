import GapCauchyCompletions.Article

namespace GapCauchyCompletions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact CauSeq.lim_const (abv := abs) x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro u
  exact Quotient.sound (CauSeq.equiv_lim u)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro _ _ _ h
  rw [h.1,h.2]
  apply Subtype.ext
  funext n
  exact mul_inv_cancel₀ ((by assumption : UniformPositiveCauchy).property.2 n).ne'⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro u
  exact CauSeq.not_limZero_of_pos u.property.1⟩

end GapCauchyCompletions.Proofs
