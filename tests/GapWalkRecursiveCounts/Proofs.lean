import GapWalkRecursiveCounts.Article

namespace GapWalkRecursiveCounts.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,i,j,p⟩
  exact (SimpleGraph.Walk.concatRec (motive := fun _ _ p => {n : ℕ // n = p.length}) ⟨0,rfl⟩ (fun _ _ a => ⟨a.val + 1, by rw [a.property, SimpleGraph.Walk.length_concat]⟩) p).property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,G,i,j,p⟩
  exact (SimpleGraph.Walk.concatRecAux (motive := fun _ _ p => {n : ℕ // n = p.length}) ⟨0,rfl⟩ (fun _ _ a => ⟨a.val + 1, by rw [a.property, SimpleGraph.Walk.length_concat]⟩) p).property⟩

end GapWalkRecursiveCounts.Proofs
