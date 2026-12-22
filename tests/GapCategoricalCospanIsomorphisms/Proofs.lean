import GapCategoricalCospanIsomorphisms.Article

namespace GapCategoricalCospanIsomorphisms.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F,G,H,K,s,t,x⟩
  exact (CatCospanTransform.leftIso x).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,F,G,H,K,s,t,x⟩
  exact (CatCospanTransform.rightIso x).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,F,G,H,K,s,t,x⟩
  exact (CatCospanTransform.baseIso x).hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨C,c,F,G⟩
  exact (CategoricalPullback.CatCommSqOver.e F G C).hom_inv_id⟩

end GapCategoricalCospanIsomorphisms.Proofs
