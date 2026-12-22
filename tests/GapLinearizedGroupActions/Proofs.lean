import GapLinearizedGroupActions.Article

namespace GapLinearizedGroupActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,x⟩
  exact CategoryTheory.Iso.inv_hom_id_apply (Rep.ofMulActionSubsingletonIsoTrivial R G Unit) x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,H,a,x⟩
  exact CategoryTheory.Iso.inv_hom_id_apply (Rep.linearizationOfMulActionIso R G H) x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨G,g,M,m,a,x⟩
  exact (Rep.toAdditive (M := M) (G := G)).apply_symm_apply x⟩

end GapLinearizedGroupActions.Proofs
