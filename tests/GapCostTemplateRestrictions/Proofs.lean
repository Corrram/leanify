import GapCostTemplateRestrictions.Article

namespace GapCostTemplateRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨m,w,G,H⟩
  intro h k
  exact ⟨fun f hf => k.1 f (h hf), k.2⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨m,n,w,f⟩
  simp [FractionalOperation.IsFractionalPolymorphismFor]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨m,w⟩
  simp [FractionalOperation.IsSymmetricFractionalPolymorphismFor,FractionalOperation.IsFractionalPolymorphismFor]⟩

end GapCostTemplateRestrictions.Proofs
