import GapStandardAugmentation.Article

namespace GapStandardAugmentation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, G⟩
  change QuasiIso (Rep.standardComplex.εToSingle₀ R G); infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, G⟩
  exact (Rep.standardComplex.compForgetAugmentedIso R G).hom_inv_id⟩

end GapStandardAugmentation.Proofs
