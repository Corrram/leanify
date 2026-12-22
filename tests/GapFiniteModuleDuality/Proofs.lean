import GapFiniteModuleDuality.Article

namespace GapFiniteModuleDuality.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ M _ _ b
  let := b.2.1
  let := Classical.typeDecidableEq b.1
  exact congrArg (fun z : b.1 → Module.Dual R M => (⟨b.1,b.2.1,z⟩ : FiniteDualFamily R M)) (Module.Basis.coe_dualBasis b.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ M _ _ b B
  let := b.2.1
  let := Classical.typeDecidableEq b.1
  apply congrArg (fun z : Matrix b.1 b.1 R => (⟨b.1,b.2.1,z⟩ : FinitePairingMatrix R))
  exact Matrix.ext (fun i j => LinearMap.BilinForm.toMatrix_apply b.2.2 B i j)⟩

end GapFiniteModuleDuality.Proofs
