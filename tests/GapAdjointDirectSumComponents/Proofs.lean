import GapAdjointDirectSumComponents.Article

namespace GapAdjointDirectSumComponents.Proofs
open Leanify.Types
open LieAlgebra

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,L,l,a,I,d,i,x⟩
  change DirectSum.component R I (fun _ => L) i (DirectSum.lof R I (fun _ => L) i x) = x
  simp⟩

end GapAdjointDirectSumComponents.Proofs
