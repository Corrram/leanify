import GapSingletonDesignations.Article

namespace GapSingletonDesignations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,a,h⟩
  rfl⟩

end GapSingletonDesignations.Proofs
