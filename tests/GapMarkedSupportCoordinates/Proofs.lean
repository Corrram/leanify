import GapMarkedSupportCoordinates.Article

namespace GapMarkedSupportCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨a,f⟩
  exact (DFinsupp.equivProdDFinsupp (α := fun i : Option ℕ => Fin (i.getD 0 + 1) → ℤ)).apply_symm_apply (a,f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨s,t,x,h⟩
  subst t
  rfl⟩

end GapMarkedSupportCoordinates.Proofs
