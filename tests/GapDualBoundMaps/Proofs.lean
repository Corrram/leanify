import GapDualBoundMaps.Article

namespace GapDualBoundMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, l, f⟩
  exact congrArg (fun u : TopHom L L => (⟨L, l, u⟩ : JBCompleteTopHomA)) (TopHom.dual.symm_apply_apply f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L, l, f⟩
  exact congrArg (fun u : BotHom L L => (⟨L, l, u⟩ : JBCompleteBotHomA)) (BotHom.dual.symm_apply_apply f)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L, l, f⟩
  exact congrArg (fun u : BoundedOrderHom L L => (⟨L, l, u⟩ : JBCompleteBoundedOrderHomA)) (BoundedOrderHom.dual.symm_apply_apply f)⟩

end GapDualBoundMaps.Proofs
