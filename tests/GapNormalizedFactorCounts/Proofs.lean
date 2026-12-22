import GapNormalizedFactorCounts.Article

namespace GapNormalizedFactorCounts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, ⟨u⟩, n, x, ⟨h⟩, p⟩
  classical
  exact factorization_eq_count (n := x) (p := p)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, M, N, t, ⟨h⟩⟩
  exact h.inf_eq⟩

end GapNormalizedFactorCounts.Proofs
