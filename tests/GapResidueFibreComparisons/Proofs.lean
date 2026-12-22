import GapResidueFibreComparisons.Article

namespace GapResidueFibreComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, S, a, s, p, q, ⟨hp⟩, ⟨hq⟩, ⟨h⟩, x⟩
  intro H
  exact (Ideal.fiberIsoOfBijectiveResidueField (S := ↥S) H).apply_symm_apply x⟩

end GapResidueFibreComparisons.Proofs
