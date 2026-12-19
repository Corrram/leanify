import GapDisjointMatroidGrounds.Article

namespace GapDisjointMatroidGrounds.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I, X, M⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I, X, M, h⟩
  exact congrArg (fun S => (⟨X, S⟩ : MatroidSumSubset)) (Matroid.disjointSigma_ground_eq (M := M) (h := h))⟩

end GapDisjointMatroidGrounds.Proofs
