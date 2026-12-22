import GapOrderTypeOfNaturals.Article

namespace GapOrderTypeOfNaturals.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l⟩
  rw [← OrderType.type_nat]
  exact OrderType.type_eq_type⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro x
  exact Subsingleton.elim _ _⟩

end GapOrderTypeOfNaturals.Proofs
