import GapProjectiveSpectrumLocalData.Article

namespace GapProjectiveSpectrumLocalData.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,g,x⟩
  let := g
  exact (Proj.affineOpenCover A).openCover.covers x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,g,x⟩
  exact Iso.hom_inv_id _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,A,g,f,x,z⟩
  let := g
  exact ProjIsoSpecTopComponent.ToSpec.mk_mem_carrier x z⟩

end GapProjectiveSpectrumLocalData.Proofs
