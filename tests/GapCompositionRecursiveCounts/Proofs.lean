import GapCompositionRecursiveCounts.Article

namespace GapCompositionRecursiveCounts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,c⟩
  exact (Composition.recOnSingleAppend (motive := fun _ c => {a : ℕ // a = c.length}) c ⟨0,rfl⟩ (fun _ _ _ a => ⟨a.val + 1, by rw [a.property]; simp [Composition.length, Composition.append, Composition.single]⟩)).property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,c⟩
  exact (Composition.recOnAppendSingle (motive := fun _ c => {a : ℕ // a = c.length}) c ⟨0,rfl⟩ (fun _ _ _ a => ⟨a.val + 1, by rw [a.property]; simp [Composition.length, Composition.append, Composition.single]⟩)).property⟩

end GapCompositionRecursiveCounts.Proofs
