import GapLinearActions.Article

namespace GapLinearActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x
  exact Ideal.primaryComponent_map_mem x.1 x.2.2.2.1 x.2.2.2.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ x
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ x
  rfl⟩

end GapLinearActions.Proofs
