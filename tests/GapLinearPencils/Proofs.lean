import GapLinearPencils.Article

namespace GapLinearPencils.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ x
  exact LinearMap.polyCharpoly_map_eq_charpoly x.2.2.2.1 x.2.2.1 x.2.2.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ x hx
  exact congrArg (Nat.cast : ℕ → ℝ) ((LinearMap.isNilRegular_iff_natTrailingDegree_charpoly_eq_nilRank x.2.2.2.1 x.2.2.2.2).mp hx)⟩

end GapLinearPencils.Proofs
