import GapEtaleQuotientCoordinates.Article

namespace GapEtaleQuotientCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨P,f⟩
  exact Equiv.symm_apply_apply _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro P
  exact P.equivMvPolynomialQuotient_symm_apply⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨P,x⟩
  simp⟩

end GapEtaleQuotientCoordinates.Proofs
