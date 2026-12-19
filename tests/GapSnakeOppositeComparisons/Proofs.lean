import GapSnakeOppositeComparisons.Article

namespace GapSnakeOppositeComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,S⟩
  exact (S.PIsoUnopOpP').hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,S⟩
  exact (S.P'IsoUnopOpP).inv_hom_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,a,S⟩
  exact (S.L₂'OpIso).hom_inv_id⟩

end GapSnakeOppositeComparisons.Proofs
