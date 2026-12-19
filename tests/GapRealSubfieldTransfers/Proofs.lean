import GapRealSubfieldTransfers.Article

namespace GapRealSubfieldTransfers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨F, K, f, k, ⟨n⟩, a, ⟨r⟩, ⟨c⟩, ⟨q⟩, y⟩
  exact congrArg (fun z => (⟨F, K, f, k, ⟨n⟩, a, ⟨r⟩, ⟨c⟩, ⟨q⟩, z⟩ : CMBaseEntry)) ((NumberField.CMExtension.equivMaximalRealSubfield F K).symm_apply_apply y)⟩

end GapRealSubfieldTransfers.Proofs
