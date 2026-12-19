import GapLowerInteriorComparisons.Article

namespace GapLowerInteriorComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  let := x.a
  simp only [CategoryTheory.Iso.hom_inv_id]
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  let := x.a
  simp only [CategoryTheory.Iso.hom_inv_id]⟩

end GapLowerInteriorComparisons.Proofs
