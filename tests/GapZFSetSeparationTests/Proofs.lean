import GapZFSetSeparationTests.Article

namespace GapZFSetSeparationTests.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p,s⟩
  intro h
  apply ZFSet.ext
  intro y
  exact ZFSet.mem_sep.trans ⟨And.left, fun hy => ⟨hy, (h.mem hy).self⟩⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨s,y⟩
  let _ : ZFSet.Definable₁ (id : ZFSet.{0} → ZFSet.{0}) := Classical.allZFSetDefinable _
  dsimp only
  rw [ZFSet.mem_map, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨z,h,rfl⟩
    exact ⟨z,h,z,h,rfl,rfl⟩
  · rintro ⟨z,h,w,_,rfl,rfl⟩
    exact ⟨z,h,rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨s,h⟩
  exact ZFSet.choice_isFunc s h⟩

end GapZFSetSeparationTests.Proofs
