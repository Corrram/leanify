import GapCochainBoundaryTerms.Article

namespace GapCochainBoundaryTerms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X, n⟩
  intro i h
  exact (X.truncGEXIso n i h).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, X, n⟩
  intro i h
  exact (X.truncLEXIso n i h).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, X, n⟩
  exact (X.truncGEXIsoOpcycles n).hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, v, a, X, n⟩
  exact (X.truncLEXIsoCycles n).hom_inv_id⟩

end GapCochainBoundaryTerms.Proofs
