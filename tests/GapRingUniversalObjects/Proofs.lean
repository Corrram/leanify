import GapRingUniversalObjects.Article

namespace GapRingUniversalObjects.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,f⟩
  exact CommRingCat.isInitial.hom_ext _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,f⟩
  exact CommRingCat.punitIsTerminal.hom_ext _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨I,R,r,x⟩
  exact (RingEquiv.piEquivPi R).apply_symm_apply x⟩

end GapRingUniversalObjects.Proofs
