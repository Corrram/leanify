import GapFiniteUpdates.Article

namespace GapFiniteUpdates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  classical
  rintro ⟨I, B, s, f, y⟩
  exact congrArg (fun z => (⟨I, B, s, z⟩ : FiniteUpdateTable)) (Function.restrict_updateFinset f y)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  classical
  rintro ⟨I, B, f, a, b, ⟨h⟩⟩
  exact Finset.sigmaLift_eq_empty.mpr fun e => (h e).elim⟩

end GapFiniteUpdates.Proofs
