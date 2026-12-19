import GapSilentSteps.Article

namespace GapSilentSteps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, S, M, p, q, a⟩ h
  exact (M.isPath_singleton (s := p) (t := q) (a := a)).mpr h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, S, M, p, q, a⟩ h
  exact (M.isPath_singleton (s := p) (t := q) (a := a)).mp h⟩

end GapSilentSteps.Proofs
