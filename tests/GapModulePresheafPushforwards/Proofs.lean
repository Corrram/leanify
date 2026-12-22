import GapModulePresheafPushforwards.Article

namespace GapModulePresheafPushforwards.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,R,S,F,f⟩
  exact (PresheafOfModules.pushforwardCompToPresheaf.{0} f).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,R,F⟩
  exact (PresheafOfModules.pushforward₀CompToPresheaf.{0} F R).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,R,S,f⟩
  exact (PresheafOfModules.restrictScalarsCompToPresheaf.{0} f).hom_inv_id⟩

end GapModulePresheafPushforwards.Proofs
