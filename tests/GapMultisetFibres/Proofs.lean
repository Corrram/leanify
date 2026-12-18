import GapMultisetFibres.Article

namespace GapMultisetFibres.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,m,f⟩
  simp [Multiset.card_sigma]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,m⟩
  simp [Multiset.keys]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro x h
  exact h.nodup_keys⟩

end GapMultisetFibres.Proofs
