import GapOperationChoices.Article

namespace GapOperationChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X m
  let _ := m
  exact m.assoc_symm'⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ X _ m
  let _ := m
  exact smul_mul_assoc⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ d n hn a
  exact d.div_cancel a hn⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X _ d n hn a
  exact d.root_cancel a hn⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X _ m a n
  exact m.factorial_nsmul_multichoose a n⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro G X m a b
  exact ⟨m.vadd a b,b,rfl⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro G X m a b
  exact ⟨m.vsub a b,b,rfl⟩⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro G X m a b
  exact ⟨m.sdiv a b,b,rfl⟩⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro G X m a b
  exact ⟨m.bracket a b,b,rfl⟩⟩

end GapOperationChoices.Proofs
