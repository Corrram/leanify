import GapTreePrefixes.Article

namespace GapTreePrefixes.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, T, x⟩
  exact congrArg (fun S => (⟨A, S, x⟩ : TreeAndPrefix)) (Descriptive.Tree.subAt_pullSub T x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, T, n, x⟩
  change ((x.val.take n).length : ℝ) + (x.val.drop n).length = x.val.length
  rw [← Nat.cast_add, ← List.length_append, List.take_append_drop]⟩

end GapTreePrefixes.Proofs
