import GapFirstMapsData.Article

namespace GapFirstMapsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X _ Y _ f ⟨h, g, rfl⟩
  let _ := QCStrAs Y (QCLang X) h
  exact ⟨h, g.toElementaryEmbedding, rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X _ Y _ f ⟨h, g, rfl⟩
  let _ := QCStrAs Y (QCLang X) h
  exact ⟨h, g.toEmbedding, rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X _ Y _ f ⟨h, g, rfl⟩
  let _ := QCStrAs Y (QCLang X) h
  exact ⟨h, g.toHom, rfl⟩⟩

end GapFirstMapsData.Proofs
