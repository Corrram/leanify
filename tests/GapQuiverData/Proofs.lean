import GapQuiverData.Article

namespace GapQuiverData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro Q _ ⟨i, j, f⟩ _ rfl
  simp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro Q _ A B
  funext i j
  exact Set.inter_comm _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X v w
  exact Subsingleton.elim _ _⟩

end GapQuiverData.Proofs
