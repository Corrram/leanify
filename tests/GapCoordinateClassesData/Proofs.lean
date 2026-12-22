import GapCoordinateClassesData.Article

namespace GapCoordinateClassesData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ W P _
  exact Quotient.exists_rep P.2.point⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ W P _
  exact Quotient.exists_rep P.2.point⟩

end GapCoordinateClassesData.Proofs
