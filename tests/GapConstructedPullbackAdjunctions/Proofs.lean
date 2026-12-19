import GapConstructedPullbackAdjunctions.Article

namespace GapConstructedPullbackAdjunctions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,R,S,F,⟨u⟩,f,⟨a⟩,M,N,x⟩
  exact ((SheafOfModules.PullbackConstruction.adjunction f).homEquiv M N).apply_symm_apply x⟩

end GapConstructedPullbackAdjunctions.Proofs
