import GapNestedLieSubobjects.Article

namespace GapNestedLieSubobjects.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ L _ _ d
  exact LieIdeal.inclusion_injective d.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ L _ _ d f _
  exact f.2.surjective_rangeRestrict⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ L _ _ d
  exact LieSubalgebra.inclusion_injective d.property⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ L _ _ e
  exact e.symm.bijective⟩

end GapNestedLieSubobjects.Proofs
