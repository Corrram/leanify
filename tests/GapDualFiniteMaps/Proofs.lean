import GapDualFiniteMaps.Article

namespace GapDualFiniteMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, l, f⟩
  exact congrArg (fun u : InfTopHom L L => (⟨L, l, u⟩ : JBCompleteInfTopHomA)) (InfTopHom.dual.symm_apply_apply f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L, l, f⟩
  exact congrArg (fun u : SupBotHom L L => (⟨L, l, u⟩ : JBCompleteSupBotHomA)) (SupBotHom.dual.symm_apply_apply f)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L, l, f⟩
  exact congrArg (fun u : BoundedLatticeHom L L => (⟨L, l, u⟩ : JBCompleteBoundedLatticeHomA)) (BoundedLatticeHom.dual.symm_apply_apply f)⟩

end GapDualFiniteMaps.Proofs
