import GapPartialSelectionImages.Article

namespace GapPartialSelectionImages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨s,f,h⟩
  intro n
  exact Set.enumerate_eq_none_of_sel f h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨s,b,f,h⟩
  exact Finset.mem_filterMap f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨r,q⟩
  exact Quot.out_eq q⟩

end GapPartialSelectionImages.Proofs
