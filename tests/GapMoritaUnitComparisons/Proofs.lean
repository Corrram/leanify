import GapMoritaUnitComparisons.Article

namespace GapMoritaUnitComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,X⟩
  exact ((MoritaEquivalence.refl R S).eqv.unitIso.app X).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,T,t,b,e,X⟩
  exact ((MoritaEquivalence.ofAlgEquiv e).eqv.unitIso.app X).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,T,t,b,e,d,X⟩
  exact ((MoritaEquivalence.trans R e d).eqv.unitIso.app X).hom_inv_id⟩

end GapMoritaUnitComparisons.Proofs
