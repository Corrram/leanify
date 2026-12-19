import GapRestrictedEquidecompositions.Article

namespace GapRestrictedEquidecompositions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro d
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro d
  let := d.1.1.group; let := d.1.1.action
  apply congrArg (Sigma.mk d.1.1)
  ext x
  simp [Equidecomp.trans, Equidecomp.refl, Equidecomp.restr, and_comm]⟩

end GapRestrictedEquidecompositions.Proofs
