import GapBaseChangeProductCones.Article

namespace GapBaseChangeProductCones.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,S,u⟩
  exact (CommRingCat.tensorProdIsoPushout R S).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,I,P,i⟩
  exact (CommRingCat.Under.piFanIsLimit P).fac _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,S,u,n,P⟩
  exact (CommRingCat.Under.tensorProductFanIso (S := S) P).hom_inv_id⟩

end GapBaseChangeProductCones.Proofs
