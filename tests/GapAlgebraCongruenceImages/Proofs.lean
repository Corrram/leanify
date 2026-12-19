import GapAlgebraCongruenceImages.Article

namespace GapAlgebraCongruenceImages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,B,a,b,f,x⟩
  let := a
  let := b
  exact (RingCon.quotientKerEquivRangeₐ f).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,B,a,b,f,c,x⟩
  let := a
  let := b
  exact (c.comapQuotientEquivRangeₐ f rfl).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,A,B,a,b,f,c,x⟩
  let := a
  let := b
  exact (RingCon.congrₐ R (d := c) f rfl).apply_symm_apply x⟩

end GapAlgebraCongruenceImages.Proofs
