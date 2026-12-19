import GapSheafFreePullback.Article

namespace GapSheafFreePullback.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ D
  let _ := D.d
  let _ := D.p
  let _ := D.a
  let _ := D.b
  let _ := D.l
  let _ := D.m
  let _ := D.h
  exact congrArg (fun y => (⟨D,y⟩ : FreePullbackMap X)) (SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom D.φ D.i)⟩

end GapSheafFreePullback.Proofs
