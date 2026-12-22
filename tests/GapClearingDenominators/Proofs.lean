import GapClearingDenominators.Article

namespace GapClearingDenominators.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ s
  exact (IsLocalization.commonDenomOfFinset s.1 s.2).property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x
  exact (IsLocalization.sec x.1 x.2).2.property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ s x _
  exact congrArg (Sigma.mk x.1.1) (IsLocalization.map_integerMultiple x.1.1 x.1.2 id x.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ s x h
  change x.1 = s at h
  subst s
  let _ := Classical.decEq R
  exact Finset.mem_image_of_mem (fun t => IsLocalization.integerMultiple x.1.1 x.1.2 id t) (Finset.mem_attach _ x.2)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ s x h
  change x.1 = s at h
  subst s
  exact ⟨x.2.val,x.2.property⟩⟩

end GapClearingDenominators.Proofs
