import GapLieModuleActions.Article

namespace GapLieModuleActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ L _ _ M
  let _ := M.2.val
  let _ := M.2.property
  exact (LieModule.ker R L M.1).zero_mem⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ L _ _ M v _ x h
  let _ := v.1.2.val
  let _ := v.1.2.property
  exact (congrArg (LieModule.toEnd R L v.1.1 x) h).trans (map_zero _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro R _ L _ _ M v _ x t _ rfl
  let _ := v.1.2.val
  let _ := v.1.2.property
  exact congrArg (Sigma.mk v.1) (LieModule.toModuleHom_apply R L v.1.1 x v.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro R _ L _ _ M N _ rfl
  let _ := M.2.val
  let _ := M.2.property
  exact fun _ h => h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro R _ L _ _ M N _ rfl
  let _ := M.2.val
  let _ := M.2.property
  exact fun _ h => le_sSup h⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro R _ L _ _ M N _ rfl
  let _ := M.2.val
  let _ := M.2.property
  exact fun y v => LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (LieSubmodule.mem_top v)⟩

end GapLieModuleActions.Proofs
