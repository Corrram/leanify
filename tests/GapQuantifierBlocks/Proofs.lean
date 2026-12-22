import GapQuantifierBlocks.Article

namespace GapQuantifierBlocks.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,n,s,φ,v⟩
  let _ := s
  exact ⟨BoundedFormula.realize_alls, BoundedFormula.realize_exs⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,n,s,φ,v⟩
  let _ := s
  exact ⟨Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_iExsUnique⟩⟩

end GapQuantifierBlocks.Proofs
