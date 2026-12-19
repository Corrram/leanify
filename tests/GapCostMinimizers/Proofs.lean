import GapCostMinimizers.Article

namespace GapCostMinimizers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,n,I,x,y⟩
  intro hx hy
  exact le_antisymm (hx y) (hy x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨m,w⟩
  constructor
  · exact FractionalOperation.IsValid.contains
  · rintro ⟨g,hg⟩ e
    rw [e] at hg
    exact Multiset.notMem_zero _ hg⟩

end GapCostMinimizers.Proofs
