import GapAdicClassData.Article

namespace GapAdicClassData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro c
  simp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro c
  simp⟩

end GapAdicClassData.Proofs
