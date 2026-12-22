import GapLocalPlotData.Article

namespace GapLocalPlotData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro S h
  exact S.2.1.isOpen_iff_preimages_plots.mp h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro p h
  exact p.2.1.isPlotOn_reparam (hu := isOpen_univ) (p := p.2.2.2.2) p.2.2.2.1.property (Set.mapsTo_univ id _) h contDiffOn_id⟩

end GapLocalPlotData.Proofs
