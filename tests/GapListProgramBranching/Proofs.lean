import GapListProgramBranching.Article

namespace GapListProgramBranching.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,g,k,n,v⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨g,k,v,w⟩
  rfl⟩

end GapListProgramBranching.Proofs
