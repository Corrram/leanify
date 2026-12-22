import GapInterpretationOfSymbols.Article

namespace GapInterpretationOfSymbols.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,s,c,v⟩
  let _ := s
  exact Term.realize_constants⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,s,f,t,v⟩
  let _ := s
  exact Term.realize_functions_apply₁⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,s,f,t,u,v⟩
  let _ := s
  exact Term.realize_functions_apply₂⟩

end GapInterpretationOfSymbols.Proofs
