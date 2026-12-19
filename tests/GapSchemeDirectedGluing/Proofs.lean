import GapSchemeDirectedGluing.Article

namespace GapSchemeDirectedGluing.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,k,F,h,d,t,i⟩
  let := k
  have : ∀ {i j : J} (u : i ⟶ j), IsOpenImmersion (F.map u) := h.down
  have := d.down
  have := t.down
  exact Scheme.IsLocallyDirected.t_id F i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,k,F,h,d,t⟩
  let := k
  have : ∀ {i j : J} (u : i ⟶ j), IsOpenImmersion (F.map u) := h.down
  have := d.down
  have := t.down
  exact (Scheme.IsLocallyDirected.isColimit F).desc_self⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨J,k,F,h,d,t⟩
  let := k
  have : ∀ {i j : J} (u : i ⟶ j), IsOpenImmersion (F.map u) := h.down
  have := d.down
  have := t.down
  exact (Scheme.IsLocallyDirected.openCover F).covers⟩

end GapSchemeDirectedGluing.Proofs
