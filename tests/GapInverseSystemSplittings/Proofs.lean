import GapInverseSystemSplittings.Article

namespace GapInverseSystemSplittings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I,l,X,i⟩
  intro x
  exact InverseSystem.piSplitLE.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I,l,X,i⟩
  intro h x
  exact (InverseSystem.piLTLim h).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨I,l,X,i⟩
  intro s F e b h j x
  exact (InverseSystem.piEquivSucc e b h j).symm_apply_apply x⟩

end GapInverseSystemSplittings.Proofs
