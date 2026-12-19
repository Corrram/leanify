import GapFloatingPointPatterns.Article

namespace GapFloatingPointPatterns.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨c,e,m,⟨h⟩⟩
  intro s
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨p,q,⟨h,i⟩⟩
  intro s
  exact ⟨rfl,rfl⟩⟩

end GapFloatingPointPatterns.Proofs
