import GapSchemeDirectedOverlaps.Article

namespace GapSchemeDirectedOverlaps.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,k,F,h,d,t,i,j,l,u,v⟩
  let := k
  have : ∀ {i j : J} (u : i ⟶ j), IsOpenImmersion (F.map u) := h.down
  have := d.down
  have := t.down
  exact Scheme.IsLocallyDirected.homOfLE_tAux F i j u v⟩

end GapSchemeDirectedOverlaps.Proofs
