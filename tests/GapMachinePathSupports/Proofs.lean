import GapMachinePathSupports.Article

namespace GapMachinePathSupports.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,S,d,M,s,t,a,h⟩
  change ({s} : Finset S) ∪ {t} = {s,t}
  ext x
  simp⟩

end GapMachinePathSupports.Proofs
