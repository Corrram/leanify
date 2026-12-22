import GapShapeHomotopyExtension.Article

namespace GapShapeHomotopyExtension.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  let := x.a
  simp only [Homotopy.ofExtend_extend]⟩

end GapShapeHomotopyExtension.Proofs
