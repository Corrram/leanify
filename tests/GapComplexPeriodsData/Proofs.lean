import GapComplexPeriodsData.Article

namespace GapComplexPeriodsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro P
  exact norm_pos_iff.mpr (P.indep.ne_zero 0)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro P
  exact norm_pos_iff.mpr (P.indep.ne_zero 1)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro P
  apply norm_pos_iff.mpr
  apply sub_ne_zero.mpr
  exact P.indep.injective.ne (show (0 : Fin 2) ≠ 1 by decide)⟩

end GapComplexPeriodsData.Proofs
