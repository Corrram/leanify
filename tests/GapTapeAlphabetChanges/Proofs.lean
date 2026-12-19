import GapTapeAlphabetChanges.Article

namespace GapTapeAlphabetChanges.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,h,i,f,p⟩
  intro a d
  exact ⟨rfl,rfl⟩⟩

end GapTapeAlphabetChanges.Proofs
