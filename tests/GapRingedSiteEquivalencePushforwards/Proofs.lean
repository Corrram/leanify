import GapRingedSiteEquivalencePushforwards.Article

namespace GapRingedSiteEquivalencePushforwards.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,R,S,E,⟨u⟩,⟨v⟩,f,g,⟨h⟩,⟨k⟩⟩
  exact ((SheafOfModules.pushforwardPushforwardEquivalence.{0} E f g h k).unitIso).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,R,S,E,⟨u⟩,⟨v⟩,f,g,⟨h⟩,⟨k⟩,M,N,x⟩
  exact ((SheafOfModules.pushforwardPushforwardAdj E.toAdjunction f g h k).homEquiv M N).symm_apply_apply x⟩

end GapRingedSiteEquivalencePushforwards.Proofs
