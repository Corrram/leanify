import GapHomologyParallelMaps.Article

namespace GapHomologyParallelMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  simp only [sub_eq_add_neg]
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ x
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ _ x
  simp only [sub_eq_add_neg]
  rfl⟩

end GapHomologyParallelMaps.Proofs
