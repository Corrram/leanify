import GapProductOneTuples.Article

namespace GapProductOneTuples.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ d
  exact congrArg (Sigma.mk d.1) ((Equiv.Perm.VectorsProdEqOne.vectorEquiv G d.1).apply_symm_apply d.2)⟩

end GapProductOneTuples.Proofs
