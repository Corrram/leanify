import GapAdmissibleProducts.Article

namespace GapAdmissibleProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K, f, h, x, hx⟩
  exact h.product_formula hx⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K, f, h, x, hx⟩
  rfl⟩

end GapAdmissibleProducts.Proofs
