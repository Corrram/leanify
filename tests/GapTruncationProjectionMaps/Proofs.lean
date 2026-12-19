import GapTruncationProjectionMaps.Article

namespace GapTruncationProjectionMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X, n⟩
  exact CochainComplex.g_shortComplexTruncLEX₃ToTruncGE X n (n+1) rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, X, n⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, I, c, X, i⟩
  exact (HomologicalComplex.extend.XIso X (i := some i) (j := i) rfl).hom_inv_id⟩

end GapTruncationProjectionMaps.Proofs
