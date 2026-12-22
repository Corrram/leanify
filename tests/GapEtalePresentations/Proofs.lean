import GapEtalePresentations.Article

namespace GapEtalePresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro P
  exact P.equivRing_x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨P,p⟩
  exact P.aeval_val_equivMvPolynomial p⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro P
  exact StandardEtalePresentation.equivRing_x _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨P,e⟩
  exact (P.mapEquiv e).equivRing_x⟩

end GapEtalePresentations.Proofs
