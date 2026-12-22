import GapAffineSheafMorphisms.Article

namespace GapAffineSheafMorphisms.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,M,N,f⟩
  exact SpecModulesToSheafFullyFaithful.preimage_map f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,M,N,f⟩
  exact Scheme.Modules.fromTildeΓNatTrans.naturality f⟩

end GapAffineSheafMorphisms.Proofs
