import GapTypeAutomorphismPermutations.Article

namespace GapTypeAutomorphismPermutations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X
  exact (CategoryTheory.Aut.isoPerm (α := X)).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,x⟩
  exact (CategoryTheory.Aut.mulEquivPerm (α := X)).apply_symm_apply x⟩

end GapTypeAutomorphismPermutations.Proofs
