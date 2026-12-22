import GapDependentChoiceExtensions.Article

namespace GapDependentChoiceExtensions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨a,l,f⟩
  exact List.Pi.cons_eta f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨a,l,f⟩
  exact Multiset.Pi.cons_eta f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨a,s,b,f⟩
  exact Finset.Pi.cons_same s a b f _⟩

end GapDependentChoiceExtensions.Proofs
