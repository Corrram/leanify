import GapTopologicalUniversalMaps.Article

namespace GapTopologicalUniversalMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ _ _ D
  let f := D.2.2.2.1
  let g := D.2.2.2.2.1
  exact congrArg (fun y => (⟨_,_,y⟩ : CategoricalTopModule R)) ((TopModuleCat.isLimitKer g).fac (CategoryTheory.Limits.KernelFork.ofι f D.2.2.2.2.2) CategoryTheory.Limits.WalkingParallelPair.zero)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ _ _ D
  let f := D.2.2.2.1
  let g := D.2.2.2.2.1
  exact congrArg (fun y => (⟨_,_,y⟩ : CategoricalTopModule R)) ((TopModuleCat.isColimitCoker f).fac (CategoryTheory.Limits.CokernelCofork.ofπ g D.2.2.2.2.2) CategoryTheory.Limits.WalkingParallelPair.one)⟩

end GapTopologicalUniversalMaps.Proofs
