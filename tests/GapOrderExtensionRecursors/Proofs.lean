import GapOrderExtensionRecursors.Article

namespace GapOrderExtensionRecursors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,f⟩
  intro b t x
  exact ⟨rfl,rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,f⟩
  intro x
  rfl⟩

end GapOrderExtensionRecursors.Proofs
