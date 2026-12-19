import GapSparseOrders.Article

namespace GapSparseOrders.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I, i, f, g⟩ h
  exact Prod.Lex.left _ _ h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I, i, f, g⟩ h
  exact h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨I, i, f, g⟩ ⟨h, r⟩
  change f.degree = g.degree at h
  change Prod.Lex (· < ·) (Finsupp.Lex (· < ·) (· < ·)) (f.degree, f) (g.degree, g)
  rw [h]
  exact Prod.Lex.right _ r⟩

end GapSparseOrders.Proofs
