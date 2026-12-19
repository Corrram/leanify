import GapListOccurrences.Article

namespace GapListOccurrences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, l⟩
  exact congrArg (Nat.cast : ℕ → ℝ) (List.length_offDiag' l)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, l⟩
  change (l.consecutivePairs.length : ℝ) = (l.tail.length : ℝ)
  simp [List.consecutivePairs]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A, l⟩
  exact congrArg (fun m => (⟨A, m⟩ : RotatedLists)) (Cycle.lists_coe l)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro x
  rfl⟩

end GapListOccurrences.Proofs
