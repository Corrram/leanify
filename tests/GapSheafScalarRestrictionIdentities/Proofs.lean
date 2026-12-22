import GapSheafScalarRestrictionIdentities.Article

namespace GapSheafScalarRestrictionIdentities.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,R,S,f,M⟩
  exact (SheafOfModules.restrictScalars.{0} f).map_id M⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,R,M,N⟩
  exact inferInstanceAs (Mono N.ι)⟩

end GapSheafScalarRestrictionIdentities.Proofs
