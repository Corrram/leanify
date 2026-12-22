import GapCyclotomicModels.Article

namespace GapCyclotomicModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨S, K, L, M, k, l, m, a, b, ⟨e⟩, ⟨f⟩, u⟩
  exact congrArg (fun y => (⟨S, K, L, M, k, l, m, a, b, ⟨e⟩, ⟨f⟩, y⟩ : FirstCyclotomicModel)) ((IsCyclotomicExtension.algEquiv S K L M).symm_apply_apply u)⟩

end GapCyclotomicModels.Proofs
