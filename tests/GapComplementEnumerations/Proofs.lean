import GapComplementEnumerations.Article

namespace GapComplementEnumerations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,d,a⟩
  let := d
  exact (derangements.atMostOneFixedPointEquivSum_derangements a).bijective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,h,i,s⟩
  let := h
  let := i
  exact (finSumEquivOfFinset (s := s) rfl rfl).bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,s,t,p,d,⟨h⟩,⟨i⟩⟩
  let := d
  exact (Equiv.Set.union' p h i).bijective⟩

end GapComplementEnumerations.Proofs
