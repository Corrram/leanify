import GapInducedLanguageStructures.Article

namespace GapInducedLanguageStructures.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,s,e⟩
  let _ := s
  exact fun _ => ⟨rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,n,s,f,x,y⟩
  let _ := s
  exact Formula.realize_graph⟩

end GapInducedLanguageStructures.Proofs
