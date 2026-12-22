import GapSpectrumFunctorMaps.Article

namespace GapSpectrumFunctorMaps.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,S,f⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,S,f⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,S,T,f,g⟩
  exact Spec.toTop.map_comp g.op f.op⟩

end GapSpectrumFunctorMaps.Proofs
