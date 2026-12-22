import GapBialgebraCompatibility.Article

namespace GapBialgebraCompatibility.Proofs
open Leanify.Types TensorProduct

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,B,a,b,f,h,k,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,B,a,b,f,h,k,x⟩
  rfl⟩

end GapBialgebraCompatibility.Proofs
