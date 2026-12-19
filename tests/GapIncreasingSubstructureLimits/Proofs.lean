import GapIncreasingSubstructureLimits.Article

namespace GapIncreasingSubstructureLimits.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,s,S⟩
  let _ := s
  exact fun _ => rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,s,S⟩
  exact ⟨rfl,rfl⟩⟩

end GapIncreasingSubstructureLimits.Proofs
