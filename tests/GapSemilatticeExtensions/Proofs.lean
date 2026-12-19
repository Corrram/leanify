import GapSemilatticeExtensions.Article

namespace GapSemilatticeExtensions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, l, f⟩
  intro x
  exact ⟨rfl, rfl, rfl, rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L, l, f⟩
  intro x
  exact ⟨rfl, rfl, rfl, rfl⟩⟩

end GapSemilatticeExtensions.Proofs
