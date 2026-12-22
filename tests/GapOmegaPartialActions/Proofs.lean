import GapOmegaPartialActions.Article

namespace GapOmegaPartialActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l,f⟩
  intro g h k x
  exact ⟨rfl,rfl,rfl⟩⟩

end GapOmegaPartialActions.Proofs
