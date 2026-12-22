import GapComplementaryShapeIndices.Article

namespace GapComplementaryShapeIndices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I, J, K, c, d, b, e, f, ⟨h⟩, k⟩
  exact h.equiv.apply_symm_apply k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I, J, K, c, d, b, e, f, ⟨h⟩, i⟩
  intro X x y
  rfl⟩

end GapComplementaryShapeIndices.Proofs
