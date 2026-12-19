import GapEmbeddingCardinalityComparison.Article

namespace GapEmbeddingCardinalityComparison.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ L _ _ d
  let _ := d.2.1
  let _ := d.2.2.1
  let _ := d.2.2.2.2.1
  let _ := d.2.2.2.2.2.val
  let _ := d.2.2.2.2.2.property.1
  exact (Algebra.IsAlgebraic.algHomEmbeddingOfSplits (F := F) (K := d.1) (L := L) d.2.2.2.2.2.property.2 d.2.2.2.1).injective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro F _ L _ _ d g _ h
  exact h.2⟩

end GapEmbeddingCardinalityComparison.Proofs
