import GapModuleSheafificationComparisons.Article

namespace GapModuleSheafificationComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,R,S,f,⟨h⟩,⟨k⟩⟩
  exact (PresheafOfModules.sheafificationCompToSheaf.{0} f).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,R,S,f,⟨h⟩,⟨k⟩⟩
  exact (PresheafOfModules.sheafificationCompForgetCompToPresheaf.{0} f).hom_inv_id⟩

end GapModuleSheafificationComparisons.Proofs
