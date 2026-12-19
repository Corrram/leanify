import GapAbelianExtensionCoordinates.Article

namespace GapAbelianExtensionCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ L _ _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ L _ _ x
  let _ := x.lieM
  let _ := x.algM
  let _ := x.abel
  let _ := x.rep
  let _ := x.act
  let e := LieAlgebra.Extension.ofTwoCocycle x.coc
  apply congrArg (Sigma.mk (⟨x.M,e⟩ : LieExtensionData R L))
  change LieAlgebra.ofProd x.coc (x.base,x.coeff) = LieAlgebra.ofProd x.coc (x.base + 0,0 + x.coeff)
  rw [add_zero,zero_add]⟩

end GapAbelianExtensionCoordinates.Proofs
