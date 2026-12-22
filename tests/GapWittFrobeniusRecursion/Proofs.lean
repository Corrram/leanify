import GapWittFrobeniusRecursion.Article

namespace GapWittFrobeniusRecursion.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨k,f,⟨c⟩,⟨d⟩,a,b,h,g⟩
  exact WittVector.RecursionBase.solution_nonzero 2 h.down g.down⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨k,f,⟨c⟩,⟨d⟩,a,b,h,g⟩
  exact WittVector.frobenius_frobeniusRotation 2 h.down g.down⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨k,f,⟨c⟩,⟨d⟩,a,b,h,g,n,u⟩
  exact WittVector.RecursionMain.succNthVal_spec 2 n a b u h.down g.down⟩

end GapWittFrobeniusRecursion.Proofs
