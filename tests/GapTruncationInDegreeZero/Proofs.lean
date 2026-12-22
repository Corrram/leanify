import GapTruncationInDegreeZero.Article

namespace GapTruncationInDegreeZero.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X, A⟩
  exact (CochainComplex.toSingle₀Equiv X A).apply_symm_apply⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, X⟩
  intro A f p
  exact (CochainComplex.truncateAugment X f p).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, X⟩
  exact (ChainComplex.alternatingConstHomologyZero X).hom_inv_id⟩

end GapTruncationInDegreeZero.Proofs
