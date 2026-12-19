import GapFreeModulePullbackExistence.Article

namespace GapFreeModulePullbackExistence.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,R,S,F,f,X⟩
  exact PresheafOfModules.pullbackObjIsDefined_free_yoneda f X⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,R,S,F,f,X,M,x⟩
  exact ((PresheafOfModules.pushforwardCompCoyonedaFreeYonedaCorepresentableBy f X).homEquiv (Y := M)).symm_apply_apply x⟩

end GapFreeModulePullbackExistence.Proofs
