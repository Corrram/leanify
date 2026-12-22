import GapElementaryDiagramRealizations.Article

namespace GapElementaryDiagramRealizations.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,s⟩
  let _ := s
  exact fun _ => rfl⟩

end GapElementaryDiagramRealizations.Proofs
