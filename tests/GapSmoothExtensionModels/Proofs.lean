import GapSmoothExtensionModels.Article

namespace GapSmoothExtensionModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,P,Q,⟨h⟩,⟨k⟩,x⟩
  exact (Algebra.Extension.H1Cotangent.equivOfFormallySmooth P Q).symm_apply_apply x⟩

end GapSmoothExtensionModels.Proofs
