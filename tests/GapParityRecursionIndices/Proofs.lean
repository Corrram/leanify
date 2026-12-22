import GapParityRecursionIndices.Article

namespace GapParityRecursionIndices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨⟨a,b⟩,u,v,n⟩
  let x := complEDSRec' (P := fun i => Fin (i+1)) a b u v n
  change x.val + x.rev.val = n
  rw [Fin.val_rev]
  omega⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨⟨a,b,c,d,e⟩,u,v,n⟩
  let x := normEDSRec' (P := fun i => Fin (i+1)) a b c d e u v n
  change x.val + x.rev.val = n
  rw [Fin.val_rev]
  omega⟩

end GapParityRecursionIndices.Proofs
