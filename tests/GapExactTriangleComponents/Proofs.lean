import GapExactTriangleComponents.Article

namespace GapExactTriangleComponents.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, d, S, ⟨h⟩⟩
  exact h.singleTriangleIso.hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, d, S, T, ⟨h⟩, ⟨k⟩, f⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, d, S, T, ⟨h⟩, ⟨k⟩, f⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, v, a, d⟩
  exact (DerivedCategory.Plus.QCompιIso V).hom_inv_id⟩

end GapExactTriangleComponents.Proofs
