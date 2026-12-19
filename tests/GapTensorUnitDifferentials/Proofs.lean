import GapTensorUnitDifferentials.Article

namespace GapTensorUnitDifferentials.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, m, I, n, c⟩
  classical
  intro i j
  rfl⟩

end GapTensorUnitDifferentials.Proofs
