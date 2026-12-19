import GapFiniteChainImplications.Article

namespace GapFiniteChainImplications.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,a,b,c⟩
  let : CompleteDistribLattice (Fin (n+1)) := .ofMinimalAxioms (Fintype.toCompleteDistribLatticeMinimalAxioms _)
  exact le_himp_iff⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,a⟩
  let : CompleteDistribLattice (Fin (n+1)) := .ofMinimalAxioms (Fintype.toCompleteDistribLatticeMinimalAxioms _)
  exact himp_self⟩

end GapFiniteChainImplications.Proofs
