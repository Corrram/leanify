import GapDualLatticeMaps.Article

namespace GapDualLatticeMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, l, f⟩
  exact congrArg (fun u : InfHom L L => (⟨L, l, u⟩ : JBCompleteInfHomA)) (InfHom.dual.symm_apply_apply f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L, l, f⟩
  exact congrArg (fun u : SupHom L L => (⟨L, l, u⟩ : JBCompleteSupHomA)) (SupHom.dual.symm_apply_apply f)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L, l, f⟩
  exact congrArg (fun u : LatticeHom L L => (⟨L, l, u⟩ : JBCompleteLatticeHomA)) (LatticeHom.dual.symm_apply_apply f)⟩

end GapDualLatticeMaps.Proofs
