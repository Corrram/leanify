import GapModuleSliceAdjunctions.Article

namespace GapModuleSliceAdjunctions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,R,X,Y,f,⟨u⟩,M⟩
  exact CategoryTheory.Functor.map_id _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,R,X,Y,f,⟨u⟩,M,N,x⟩
  exact ((SheafOfModules.overMapPushforwardAdj.{0} R f).homEquiv M N).symm_apply_apply x⟩

end GapModuleSliceAdjunctions.Proofs
