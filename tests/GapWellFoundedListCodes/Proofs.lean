import GapWellFoundedListCodes.Article

namespace GapWellFoundedListCodes.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,m⟩
  exact Nat.zero_add (n+m)⟩

end GapWellFoundedListCodes.Proofs
