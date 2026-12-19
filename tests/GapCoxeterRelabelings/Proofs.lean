import GapCoxeterRelabelings.Article

namespace GapCoxeterRelabelings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X x
  exact ⟨x.2.2, rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X x
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X x
  let s := x.1.toCoxeterSystem
  change (↑(Multiplicative.toAdd (s.lengthParity (s.simple (x.2.1.symm x.2.2.1)))).val : ℝ) = 1
  rw [CoxeterSystem.lengthParity_simple]
  change (↑(1 : ℕ) : ℝ) = 1
  exact Nat.cast_one⟩

end GapCoxeterRelabelings.Proofs
