import GapRegularityPartitionSizes.Article

namespace GapRegularityPartitionSizes.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,d,s,P,m,a,b,h⟩
  let := d
  exact Finpartition.equitabilise_isEquipartition⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,d,s,P,G,a,e,U⟩
  let := d
  let := a
  exact (Finpartition.card_nonuniformWitnesses_le (P := P) (G := G) (ε := e) (s := U)).trans (Finset.card_filter_le _ _)⟩

end GapRegularityPartitionSizes.Proofs
