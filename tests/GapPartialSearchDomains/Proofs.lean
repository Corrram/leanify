import GapPartialSearchDomains.Article

namespace GapPartialSearchDomains.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro f
  exact Nat.rfindOpt_dom⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨f,a,b⟩
  exact StateTransition.mem_eval⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨s,f⟩
  intro h
  exact h.recursiveIn₂⟩

end GapPartialSearchDomains.Proofs
