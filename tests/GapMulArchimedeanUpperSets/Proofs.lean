import GapMulArchimedeanUpperSets.Article

namespace GapMulArchimedeanUpperSets.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ _ _ x
  exact MulArchimedeanClass.subsemigroup_eq_subgroup_of_ne_top x.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ _ _ x
  rfl⟩

end GapMulArchimedeanUpperSets.Proofs
