import GapNilpotentDividedPowers.Article

namespace GapNilpotentDividedPowers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I,h,n,b,x⟩
  classical
  exact DividedPowers.OfSquareZero.dpow_of_two_le h.down b.down x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,p,⟨l⟩,⟨c⟩,h,x⟩
  classical
  exact DividedPowers.CharP.dpow_of_prime_le R p h.down le_rfl x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,I,p,⟨l⟩,⟨c⟩,h,x⟩
  classical
  exact DividedPowers.IsNilpotent.dpow_of_prime_le c h.down le_rfl x⟩

end GapNilpotentDividedPowers.Proofs
