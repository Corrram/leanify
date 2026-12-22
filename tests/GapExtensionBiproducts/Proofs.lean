import GapExtensionBiproducts.Article

namespace GapExtensionBiproducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, ⟨d⟩, A, B, C, n⟩
  exact (CategoryTheory.Abelian.Ext.biprodAddEquiv (X₁ := A) (X₂ := B) (Y := C) (n := n)).symm_apply_apply⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, ⟨d⟩, A, B, C, n⟩
  exact (CategoryTheory.Abelian.Ext.addEquivBiprod (X := C) (Y₁ := A) (Y₂ := B) (n := n)).symm_apply_apply⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, ⟨d⟩, C, n⟩
  intro J _ Y b h
  exact (CategoryTheory.Abelian.Ext.biproductAddEquiv h C n).symm_apply_apply⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, v, a, ⟨d⟩, C, n⟩
  intro J _ Y b h
  exact (CategoryTheory.Abelian.Ext.addEquivBiproduct C h n).symm_apply_apply⟩

end GapExtensionBiproducts.Proofs
