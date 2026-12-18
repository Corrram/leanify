import GapMultiplicityLists.Article

namespace GapMultiplicityLists.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X m
  classical
  exact Multiset.toFinsupp_toMultiset m⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X f
  classical
  exact Multiset.equivDFinsupp.apply_symm_apply f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X m
  classical
  exact congrArg (fun n : ℕ => (n : ℝ)) (Multiset.card_toEnumFinset m)⟩

end GapMultiplicityLists.Proofs
