import GapGluedDiagramColimits.Article

namespace GapGluedDiagramColimits.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨S,J,c,D,d,k,i⟩
  exact Iso.hom_inv_id _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨S,J,c,D,d,k⟩
  let := c
  have : ∀ {i j : S.directedAffineCover.I₀} (h : i ⟶ j), PreservesColimitsOfShape J (MorphismProperty.Over.pullback (@IsOpenImmersion) ⊤ (S.directedAffineCover.trans h)) := k.down
  exact d.isColimitGluedCocone.desc_self⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨S,J,c,D,d,k⟩
  rfl⟩

end GapGluedDiagramColimits.Proofs
