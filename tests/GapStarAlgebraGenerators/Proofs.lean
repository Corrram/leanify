import GapStarAlgebraGenerators.Article

namespace GapStarAlgebraGenerators.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ _ A _ _ _ _ S
  exact congrArg (fun T : StarSubalgebra R A => (T : Set A)) (StarAlgebra.adjoin_eq_starClosure_adjoin R S)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ _ A _ _ _ _ S x h
  change S = ⊤ at h
  subst S
  change x ∈ (⊤ : Subalgebra R A).starClosure
  rw [Subalgebra.mem_starClosure, top_sup_eq]
  exact Set.mem_univ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ A _ _ S x h
  exact NonUnitalAlgebra.mem_adjoin_of_mem R h⟩

end GapStarAlgebraGenerators.Proofs
