import GapProductOneRotations.Article

namespace GapProductOneRotations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ x
  simp only [Equiv.Perm.VectorsProdEqOne.rotate_rotate]⟩

end GapProductOneRotations.Proofs
