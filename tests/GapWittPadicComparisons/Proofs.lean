import GapWittPadicComparisons.Article

namespace GapWittPadicComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro f
  exact (WittVector.equiv 2).symm_apply_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,f⟩
  exact (TruncatedWittVector.zmodEquivTrunc 2 n).apply_symm_apply _⟩

end GapWittPadicComparisons.Proofs
