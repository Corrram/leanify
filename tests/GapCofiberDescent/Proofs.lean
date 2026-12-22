import GapCofiberDescent.Article

namespace GapCofiberDescent.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  simp only [HomologicalComplex.homotopyCofiber.inr_desc]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  simp only [HomologicalComplex.homotopyCofiber.inrCompHomotopy_hom _ _ _ _ (show (ComplexShape.up ℤ).Rel x.2.2.2 (x.2.2.2+1) from rfl)]
  rfl⟩

end GapCofiberDescent.Proofs
