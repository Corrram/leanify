import GapModulePullbackSheafifications.Article

namespace GapModulePullbackSheafifications.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,R,S,F,⟨u⟩,f,⟨a⟩⟩
  exact (SheafOfModules.pullbackIso.{0} f).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,R,S,F,⟨u⟩,f,⟨a⟩⟩
  exact (SheafOfModules.sheafificationCompPullback.{0} f).hom_inv_id⟩

end GapModulePullbackSheafifications.Proofs
