import GapNumberedCoxeterMatrices.Article

namespace GapNumberedCoxeterMatrices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro D
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro D
  norm_num [NumberedCoxeterRank, CoxeterTypeI]⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro D
  norm_num [NumberedCoxeterRank, CoxeterTypeE6]⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro D
  norm_num [NumberedCoxeterRank, CoxeterTypeE7]⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro D
  norm_num [NumberedCoxeterRank, CoxeterTypeE8]⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro D
  norm_num [NumberedCoxeterRank, CoxeterTypeF4]⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro D
  norm_num [NumberedCoxeterRank, CoxeterTypeG2]⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro D
  norm_num [NumberedCoxeterRank, CoxeterTypeH3]⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro D
  norm_num [NumberedCoxeterRank, CoxeterTypeH4]⟩

end GapNumberedCoxeterMatrices.Proofs
