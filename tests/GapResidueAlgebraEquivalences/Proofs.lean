import GapResidueAlgebraEquivalences.Article

namespace GapResidueAlgebraEquivalences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,P,f,h,g,x⟩
  exact Ideal.ResidueField.liftₐ_algebraMap _ f h.down g.down x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,P,f,h,x⟩
  rfl⟩

end GapResidueAlgebraEquivalences.Proofs
