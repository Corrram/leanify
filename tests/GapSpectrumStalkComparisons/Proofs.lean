import GapSpectrumStalkComparisons.Article

namespace GapSpectrumStalkComparisons.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,x⟩
  exact (StructureSheaf.stalkIso R x).bijective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,x⟩
  exact (StructureSheaf.commRingCatStalkEquivModuleStalk R x).bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro R
  exact Iso.hom_inv_id _⟩

end GapSpectrumStalkComparisons.Proofs
