import GapSquareDualityComparisons.Article

namespace GapSquareDualityComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,W,X,Y,Z,f,g,h,k,⟨s⟩⟩
  exact (CommSq.coneOp s).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,W,X,Y,Z,f,g,h,k,⟨s⟩⟩
  exact (CommSq.coconeOp s).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,W,X,Y,Z,f,g,h,k,⟨s⟩⟩
  exact (CommSq.coneUnop s.op).hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨C,c,W,X,Y,Z,f,g,h,k,⟨s⟩⟩
  exact (CommSq.coconeUnop s.op).hom_inv_id⟩

end GapSquareDualityComparisons.Proofs
