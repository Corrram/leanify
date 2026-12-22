import GapGraphIsomorphismData.Article

namespace GapGraphIsomorphismData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro f g rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro G f rfl
  rfl⟩

end GapGraphIsomorphismData.Proofs
