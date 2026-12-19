import GapFiniteModuleRepresentations.Article

namespace GapFiniteModuleRepresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,⟨h⟩,x⟩
  exact (Module.Finite.reprEquiv R M).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,⟨h⟩,x⟩
  exact (Module.Finite.reprEquivₛ R M).apply_symm_apply x⟩

end GapFiniteModuleRepresentations.Proofs
