import GapIdealRadicalDiagrams.Article

namespace GapIdealRadicalDiagrams.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,J,n⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,J,K,⟨h⟩,A⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,J,K,⟨h⟩,A⟩
  exact ((localCohomology.SelfLERadical.castEquivalence h).unitIso.app A).hom_inv_id⟩

end GapIdealRadicalDiagrams.Proofs
