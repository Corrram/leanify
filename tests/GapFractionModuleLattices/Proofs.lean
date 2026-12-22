import GapFractionModuleLattices.Article

namespace GapFractionModuleLattices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ _ x
  let _ := x.2.1.property
  exact congrArg (Sigma.mk x.1) (Module.Basis.extendOfIsLattice_apply (FractionRing R) x.2.2.1 x.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ _ x
  exact (ExtendFractionLatticeBasis x).2.1.ne_zero _⟩

end GapFractionModuleLattices.Proofs
