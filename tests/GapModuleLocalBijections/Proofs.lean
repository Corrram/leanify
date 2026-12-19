import GapModuleLocalBijections.Article

namespace GapModuleLocalBijections.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,R,M,N,P,J,f,⟨h⟩,⟨k⟩,⟨w⟩,x⟩
  exact (PresheafOfModules.homEquivOfIsLocallyBijective f w).symm_apply_apply x⟩

end GapModuleLocalBijections.Proofs
