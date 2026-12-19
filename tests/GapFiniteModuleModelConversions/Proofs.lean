import GapFiniteModuleModelConversions.Article

namespace GapFiniteModuleModelConversions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,a,b,⟨f⟩,x⟩
  exact (FGModuleRepr.ofFiniteEquiv R M).symm_apply_apply x⟩

end GapFiniteModuleModelConversions.Proofs
