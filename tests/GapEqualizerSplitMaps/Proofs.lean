import GapEqualizerSplitMaps.Article

namespace GapEqualizerSplitMaps.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,f,r,⟨h⟩,s⟩
  exact (splitMonoOfEqualizer C h s).id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,f,r,⟨h⟩,s⟩
  exact (splitEpiOfCoequalizer C h s).id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,f,s,⟨h⟩,t⟩
  exact (splitMonoOfIdempotentOfIsLimitFork C h t).id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨C,c,X,Y,Z,f,g,h,s,t⟩
  rfl⟩

end GapEqualizerSplitMaps.Proofs
