import GapHomologyFactorizationMaps.Article

namespace GapHomologyFactorizationMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ x
  let h := x.2.2.2.2.2.2
  let _ := h.2.2.down.1
  let _ := h.2.2.down.2.1
  exact congrArg (fun y => (⟨x.2.1.pt,x.1.homology,y⟩ : Leanify.Types.ArrowsOf C)) (CategoryTheory.ShortComplex.HomologyData.ofEpiMonoFactorisation.π_comp_isoHomology_hom x.1 h.1 h.2.1 h.2.2.down.2.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ _ x
  let h := x.2.2.2.2.2.2
  let _ := h.2.2.down.1
  let _ := h.2.2.down.2.1
  exact congrArg (fun y => (⟨x.1.homology,x.2.2.1.pt,y⟩ : Leanify.Types.ArrowsOf C)) (CategoryTheory.ShortComplex.HomologyData.ofEpiMonoFactorisation.isoHomology_hom_comp_ι x.1 h.1 h.2.1 h.2.2.down.2.2)⟩

end GapHomologyFactorizationMaps.Proofs
