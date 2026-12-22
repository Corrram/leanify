import GapPrincipalAdeles.Article

namespace GapPrincipalAdeles.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,x⟩
  exact ⟨x,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro y
  exact Rat.infinitePlace_apply Rat.infinitePlace y⟩

end GapPrincipalAdeles.Proofs
