import GapPositiveMinima.Article

namespace GapPositiveMinima.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  classical
  intro x
  have h : ∃ n : ℕ+, n ∈ x.1 := ⟨x.2.val, x.2.property⟩
  exact Nat.cast_le.mpr (show (PNat.find h).val ≤ x.2.val.val from PNat.find_min' h x.2.property)⟩

end GapPositiveMinima.Proofs
