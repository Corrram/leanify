import GapDualCompleteMaps.Article

namespace GapDualCompleteMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, l, f⟩
  exact congrArg (fun u : sInfHom L L => (⟨L, l, u⟩ : JBCompletesInfHomA)) (sInfHom.dual.symm_apply_apply f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L, l, f⟩
  exact congrArg (fun u : sSupHom L L => (⟨L, l, u⟩ : JBCompletesSupHomA)) (sSupHom.dual.symm_apply_apply f)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L, l, f⟩
  exact congrArg (fun u : CompleteLatticeHom L L => (⟨L, l, u⟩ : JBCompleteCompleteLatticeHomA)) (CompleteLatticeHom.dual.symm_apply_apply f)⟩

end GapDualCompleteMaps.Proofs
