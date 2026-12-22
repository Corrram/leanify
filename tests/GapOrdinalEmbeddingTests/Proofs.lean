import GapOrdinalEmbeddingTests.Article

namespace GapOrdinalEmbeddingTests.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro o
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro c
  exact Cardinal.lift_id c⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro o
  exact (Ordinal.pred_succ_gi.choice_eq _ _).trans (Ordinal.pred_succ_gi.l_u_eq o)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro c
  exact (Cardinal.gciOrdCard.choice_eq _ _).trans (Cardinal.gciOrdCard.leftInverse_u_l c)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro n
  exact (Cardinal.gciENat.choice_eq _ _).trans (Cardinal.gciENat.leftInverse_u_l n)⟩

end GapOrdinalEmbeddingTests.Proofs
