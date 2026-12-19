import GapProductGaloisActions.Article

namespace GapProductGaloisActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ d
  rfl⟩

end GapProductGaloisActions.Proofs
