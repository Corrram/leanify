import GapBoundaryAndPathPresentations.Article

namespace GapBoundaryAndPathPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,s,h,i⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨l,h,i⟩
  rfl⟩

end GapBoundaryAndPathPresentations.Proofs
