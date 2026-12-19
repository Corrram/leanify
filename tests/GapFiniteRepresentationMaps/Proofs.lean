import GapFiniteRepresentationMaps.Article

namespace GapFiniteRepresentationMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,A,B,f,x⟩
  exact (FDRep.isoToLinearEquiv f).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,A,B,x⟩
  exact (FDRep.forget₂HomLinearEquiv A B).apply_symm_apply x⟩

end GapFiniteRepresentationMaps.Proofs
