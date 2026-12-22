import GapDiscreteLightAdjunctions.Article

namespace GapDiscreteLightAdjunctions.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f⟩
  exact Equiv.apply_symm_apply _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f⟩
  exact Equiv.symm_apply_apply _ _⟩

end GapDiscreteLightAdjunctions.Proofs
