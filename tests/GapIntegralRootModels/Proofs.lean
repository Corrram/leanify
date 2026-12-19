import GapIntegralRootModels.Article

namespace GapIntegralRootModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,⟨d⟩,⟨e⟩,⟨t⟩,⟨c⟩,x,⟨h⟩,⟨k⟩⟩
  exact IsAdjoinRoot.mkOfAdjoinEqTop_root h k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,⟨d⟩,⟨e⟩,⟨t⟩,⟨c⟩,x,⟨h⟩,⟨k⟩⟩
  exact IsAdjoinRoot.mkOfAdjoinEqTop_root h k⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,⟨d⟩,⟨e⟩,x,⟨h⟩⟩
  exact IsAdjoinRootMonic.mkOfAdjoinEqTop'_root h⟩

end GapIntegralRootModels.Proofs
