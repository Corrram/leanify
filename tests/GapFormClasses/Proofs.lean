import GapFormClasses.Article

namespace GapFormClasses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨F, i, G, k⟩ h
  change CuspFormClass F G k at h
  change ModularFormClass F G k
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨F, i, G, k⟩ h
  change ModularFormClass F G k at h
  exact h.toSlashInvariantFormClass⟩

end GapFormClasses.Proofs
