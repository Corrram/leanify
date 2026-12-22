import GapSubobjectChainConditions.Article

namespace GapSubobjectChainConditions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,f,⟨h⟩,⟨k⟩⟩
  let : IsArtinianObject Y := ⟨k⟩
  exact (isArtinianObject_of_mono f).prop⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,f,⟨h⟩,⟨k⟩⟩
  let : IsNoetherianObject Y := ⟨k⟩
  exact (isNoetherianObject_of_mono f).prop⟩

end GapSubobjectChainConditions.Proofs
