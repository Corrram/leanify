import GapModuleSheafPushforwardChanges.Article

namespace GapModuleSheafPushforwardChanges.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,R,S,F,⟨u⟩,G,⟨v⟩,f,e⟩
  exact (SheafOfModules.pushforwardNatIso.{0} f e).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,R,S,F,⟨u⟩,G,⟨v⟩,f,e⟩
  exact (SheafOfModules.pushforwardCongr₂.{0} f e rfl).hom_inv_id⟩

end GapModuleSheafPushforwardChanges.Proofs
