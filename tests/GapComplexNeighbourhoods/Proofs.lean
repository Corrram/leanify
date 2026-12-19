import GapComplexNeighbourhoods.Article

namespace GapComplexNeighbourhoods.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, I, c, X, j⟩
  intro i k hi hk
  exact (X.cyclesIsoSc' i j k hi hk).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, I, c, X, j⟩
  intro i k hi hk
  exact (X.opcyclesIsoSc' i j k hi hk).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, I, c, X, j⟩
  intro i k hi hk
  exact (X.homologyIsoSc' i j k hi hk).hom_inv_id⟩

end GapComplexNeighbourhoods.Proofs
