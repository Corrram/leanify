import GapFreeSheafEvaluations.Article

namespace GapFreeSheafEvaluations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ D
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ D
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ D
  rfl⟩

end GapFreeSheafEvaluations.Proofs
