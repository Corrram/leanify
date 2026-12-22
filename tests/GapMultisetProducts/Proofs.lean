import GapMultisetProducts.Article

namespace GapMultisetProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,m,n⟩
  exact congrArg (fun k : ℕ => (k : ℝ)) (Multiset.card_product (s := m) (t := n))⟩

end GapMultisetProducts.Proofs
