import GapIndexedFilterBounds.Article

namespace GapIndexedFilterBounds.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I, X, i, f⟩
  exact iInf_le (fun j => Filter.comap (Function.eval j) (f j)) i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I, X, i, f⟩
  exact le_iSup (fun j => Filter.comap (Function.eval j) (f j)) i⟩

end GapIndexedFilterBounds.Proofs
