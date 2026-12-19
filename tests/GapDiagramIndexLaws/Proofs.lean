import GapDiagramIndexLaws.Article

namespace GapDiagramIndexLaws.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, J, n⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨u, p, q⟩
  rfl⟩

end GapDiagramIndexLaws.Proofs
