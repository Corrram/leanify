import GapHurwitzTransformSymmetries.Article

namespace GapHurwitzTransformSymmetries.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨a,s⟩
  exact (HurwitzZeta.hurwitzEvenFEPair a).functional_equation₀ s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨a,s⟩
  exact (HurwitzZeta.hurwitzOddFEPair a).functional_equation₀ s⟩

end GapHurwitzTransformSymmetries.Proofs
