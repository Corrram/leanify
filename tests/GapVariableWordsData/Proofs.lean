import GapVariableWordsData.Article

namespace GapVariableWordsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X L n rfl
  obtain ⟨i, _⟩ := L.2.proper
  exact Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X S m rfl n rfl
  choose f hf using S.2.2.proper
  have hinj : Function.Injective f := by
    intro i j h
    exact Sum.inr.inj ((hf i).symm.trans ((congrArg S.2.2.idxFun h).trans (hf j)))
  have h := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at h
  exact Nat.cast_le.mpr h⟩

end GapVariableWordsData.Proofs
