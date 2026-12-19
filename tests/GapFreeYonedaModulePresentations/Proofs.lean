import GapFreeYonedaModulePresentations.Article

namespace GapFreeYonedaModulePresentations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,R,X⟩
  exact ⟨X⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,R,M⟩
  exact M.isColimitFreeYonedaCoproductsCokernelCofork.fac _ WalkingParallelPair.one⟩

end GapFreeYonedaModulePresentations.Proofs
