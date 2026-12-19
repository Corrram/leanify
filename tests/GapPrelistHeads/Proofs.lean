import GapPrelistHeads.Article

namespace GapPrelistHeads.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,a,l⟩
  exact ⟨rfl,rfl⟩⟩

end GapPrelistHeads.Proofs
