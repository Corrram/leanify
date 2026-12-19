import GapSeparableGenerationData.Article

namespace GapSeparableGenerationData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ L _ _ d
  let _ := d.2.property.1
  let _ := d.2.property.2
  exact (Module.Basis.mapPowExpCharPowOfIsSeparable d.2.val.2.2.1 d.2.val.2.2.2 d.2.val.1).ne_zero d.2.val.2.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro F _ L _ _ d h
  exact MvPolynomial.aeval_toPolynomialAdjoinImageCompl_eq_zero (a := d.2.2.1) (F := d.2.1) h d.2.2.2⟩

end GapSeparableGenerationData.Proofs
