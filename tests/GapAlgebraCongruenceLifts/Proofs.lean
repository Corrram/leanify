import GapAlgebraCongruenceLifts.Article

namespace GapAlgebraCongruenceLifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,B,a,b,f,c,h,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,B,a,b,f,x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,A,B,a,b,f,c,h,x⟩
  let := a
  let := b
  rfl⟩

end GapAlgebraCongruenceLifts.Proofs
