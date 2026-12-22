import GapCompositionListSplits.Article

namespace GapCompositionListSplits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,l,c⟩
  exact List.map_length_splitWrtComposition l c⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨m,n,c,h⟩
  exact c.cast_heq h.down⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨n,c,i⟩
  exact c.blocksFun_pos i⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨n,c⟩
  exact (compositionAsSetEquiv n).symm_apply_apply c⟩

end GapCompositionListSplits.Proofs
