import GapProjectiveSectionRings.Article

namespace GapProjectiveSectionRings.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,g,U⟩
  let := g
  exact ⟨Subring.zero_mem _, Subring.one_mem _⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,g,U⟩
  let := g
  exact Iso.hom_inv_id _⟩

end GapProjectiveSectionRings.Proofs
