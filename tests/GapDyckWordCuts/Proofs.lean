import GapDyckWordCuts.Article

namespace GapDyckWordCuts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p,i,h⟩
  apply DyckWord.ext
  exact List.take_append_drop i p.toList⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨i,rfl⟩
  exact ⟨rfl,rfl⟩⟩

end GapDyckWordCuts.Proofs
