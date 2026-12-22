import GapEvaluatedModuleCones.Article

namespace GapEvaluatedModuleCones.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,R,J,j,F,s,h,q,k⟩
  exact (PresheafOfModules.evaluationJointlyReflectsLimits F s h).fac q k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,R,J,j,F,s,h,q,k⟩
  exact (PresheafOfModules.evaluationJointlyReflectsColimits F s h).fac q k⟩

end GapEvaluatedModuleCones.Proofs
