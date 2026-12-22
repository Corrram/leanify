import GapNestedRingQuotients.Article

namespace GapNestedRingQuotients.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,c,d,h,x⟩
  exact (RingCon.quotientQuotientEquivQuotient c d h.down).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,S,f,g,h,y⟩
  exact (RingCon.quotientKerEquivOfRightInverse f g h.down).apply_symm_apply y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,S,f,d,y⟩
  exact (RingCon.congr (d := d) f rfl).apply_symm_apply y⟩

end GapNestedRingQuotients.Proofs
