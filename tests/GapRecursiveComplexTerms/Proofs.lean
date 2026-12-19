import GapRecursiveComplexTerms.Article

namespace GapRecursiveComplexTerms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, S, n⟩
  intro t
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, S, n⟩
  intro t
  exact ⟨rfl, (ChainComplex.mkXIso S.X₃ S.X₂ S.X₁ S.g S.f S.zero t n).hom_inv_id⟩⟩

end GapRecursiveComplexTerms.Proofs
