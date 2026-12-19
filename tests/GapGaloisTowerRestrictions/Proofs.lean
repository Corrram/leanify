import GapGaloisTowerRestrictions.Article

namespace GapGaloisTowerRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ L _ _ x
  let _ := x.1.property
  exact congrArg (Sigma.mk x.1) ((Normal.algHomEquivAut K L x.1.val).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ L _ _ x
  let _ := x.1.property
  exact congrArg (Sigma.mk x.1) ((Normal.algHomEquivAut K L x.1.val).apply_symm_apply x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro K _ L _ _ x h
  let _ := x.2.property.1
  let _ := x.2.property.2.1
  let _ := x.2.property.2.2
  exact (congrArg (IsGaloisGroup.restrictHom (L ≃ₐ[K] L) (x.1 ≃ₐ[K] x.1) K x.1 L) h).trans (map_one _)⟩

end GapGaloisTowerRestrictions.Proofs
