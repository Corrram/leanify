import GapResidueStabilizerAction.Article

namespace GapResidueStabilizerAction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, B, a, G, g, P, Q, ⟨c⟩, ⟨h⟩⟩
  intro K L _ _ _ _ _ _ _ _ _ _ _ x y
  exact map_mul (IsFractionRing.stabilizerHom G P Q K L) x y⟩

end GapResidueStabilizerAction.Proofs
