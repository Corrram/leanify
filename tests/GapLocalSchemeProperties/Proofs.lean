import GapLocalSchemeProperties.Article

namespace GapLocalSchemeProperties.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f⟩
  exact surjective_iff f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f,h⟩
  have := h.down
  exact f.presieve₀_cover (P := @Surjective) h.down⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,f,P,h⟩
  exact h.down.choose_spec⟩

end GapLocalSchemeProperties.Proofs
