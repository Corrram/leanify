import GapArithmeticSummandIdentities.Article

namespace GapArithmeticSummandIdentities.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,s,⟨h⟩,χ,x,y⟩
  exact map_mul (dirichletSummandHom χ h) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨s,l,⟨h⟩⟩
  exact s.selbergTerms_pos h⟩

end GapArithmeticSummandIdentities.Proofs
