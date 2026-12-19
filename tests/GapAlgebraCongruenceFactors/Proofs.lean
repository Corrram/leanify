import GapAlgebraCongruenceFactors.Article

namespace GapAlgebraCongruenceFactors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,a,c,d,h,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,a,c,d,h,x⟩
  let := a
  exact (RingCon.quotientQuotientEquivQuotientₐ R h.down).apply_symm_apply x⟩

end GapAlgebraCongruenceFactors.Proofs
