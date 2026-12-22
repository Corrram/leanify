import GapPresentationAssignments.Article

namespace GapPresentationAssignments.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ x
  exact PresentedGroup.toGroup.of x.2.2.1.property⟩

end GapPresentationAssignments.Proofs
