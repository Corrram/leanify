import GapRecursiveDifferentials.Article

namespace GapRecursiveDifferentials.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X, Y, f⟩
  intro t
  exact CochainComplex.mk'_d_1_0 X Y f t⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, X, Y, f, n⟩
  intro t
  exact (ChainComplex.mk'XIso X Y f t n).hom_inv_id⟩

end GapRecursiveDifferentials.Proofs
