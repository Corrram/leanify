import GapIdealBasisExpansions.Article

namespace GapIdealBasisExpansions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, ⟨d⟩, a, J, x, ⟨h⟩, b, j⟩
  exact Ideal.basisSpanSingleton_apply b h j⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, M, J, I, v, f⟩
  exact Ideal.finsuppTotal_apply I f⟩

end GapIdealBasisExpansions.Proofs
