import GapModuleSheafSliceUnits.Article

namespace GapModuleSheafSliceUnits.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,R,X,⟨u⟩,M,N,x⟩
  exact ((SheafOfModules.overPushforwardOverAdj (R := R) X).homEquiv M N).apply_symm_apply x⟩

end GapModuleSheafSliceUnits.Proofs
