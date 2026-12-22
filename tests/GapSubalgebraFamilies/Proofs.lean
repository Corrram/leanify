import GapSubalgebraFamilies.Article

namespace GapSubalgebraFamilies.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  let _ : Nonempty x.I := ⟨x.i⟩
  exact congrArg (Sigma.mk x.B) (Subalgebra.iSupLift_inclusion x.K (dir := x.dir) (f := x.f) (hf := x.agree) (hT := le_rfl) x.x (le_iSup x.K x.i))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x h i _
  exact h i⟩

end GapSubalgebraFamilies.Proofs
