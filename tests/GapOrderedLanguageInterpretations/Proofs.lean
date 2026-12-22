import GapOrderedLanguageInterpretations.Article

namespace GapOrderedLanguageInterpretations.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,o,⟨s,h⟩⟩
  let _ := o
  let _ := s
  let _ := h
  refine ⟨realize_noTopOrder L ℕ, fun e => ?_, fun e => ?_⟩
  · let _ := realize_noBotOrder_iff.mp e
    obtain ⟨m,hm⟩ := exists_not_ge (0 : ℕ)
    exact hm (Nat.zero_le m)
  · let _ := realize_denselyOrdered_iff.mp e
    obtain ⟨n,hn,hn'⟩ := exists_between (Nat.zero_lt_one)
    omega⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,o,⟨s,h⟩,t,u,v,xs⟩
  let _ := o
  let _ := s
  let _ := h
  exact ⟨Term.realize_le, Term.realize_lt⟩⟩

end GapOrderedLanguageInterpretations.Proofs
