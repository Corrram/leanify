import GapProductLatticeEvaluations.Article

namespace GapProductLatticeEvaluations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, l, x, y⟩
  exact ⟨rfl, rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L, l, x, y⟩
  exact ⟨rfl,rfl,rfl⟩⟩

end GapProductLatticeEvaluations.Proofs
