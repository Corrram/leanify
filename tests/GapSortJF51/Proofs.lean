import GapSortJF51.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF51.Proofs
open GapSortJF51 Leanify.Types CategoryTheory AlgebraicGeometry

/- pullbackmember -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; simp_all, by
  unfold claim0; intro C _ X Y f Z g S hS T hT h; obtain ⟨_, S⟩ := S; replace hS := hS.symm; subst hS; subst h; have e : JFSievePullbackOf ⟨X, S⟩ f = ⟨Y, S.pullback f⟩ := dite_eq_left rfl; delta JFSievePullbackOf at e; rw [e]; exact ⟨fun ⟨_, h⟩ => ⟨rfl, h⟩, fun ⟨_, h⟩ => ⟨rfl, h⟩⟩⟩
/- precomposition -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ X Y f Z g S hS T hT h; obtain ⟨_, S⟩ := S; replace hS := hS.symm; subst hS; obtain ⟨_, h⟩ := h; exact ⟨rfl, S.downward_closed h g⟩⟩
/- pullbackmaximal -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; simp_all, by
  unfold claim2; intro C _ X Y f Z g S hS T hT h; obtain ⟨_, S⟩ := S; replace hS := hS.symm; subst hS; obtain ⟨_, h⟩ := h; have e : JFSievePullbackOf ⟨X, S⟩ f = ⟨Y, S.pullback f⟩ := dite_eq_left rfl; delta JFSievePullbackOf at e; rw [e]; exact congrArg (Sigma.mk Y) (S.pullback_eq_top_of_mem h)⟩
/- generatemember -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ X Y f Z g S hS R hR h; obtain ⟨_, R⟩ := R; replace hR := hR.symm; subst hR; obtain ⟨rfl, _, h⟩ := h; exact ⟨rfl, Y, g, f, h, rfl⟩⟩
/- maximalmember -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ X Y f Z g S hS R hR h; subst h; exact ⟨rfl, trivial⟩⟩
/- pushforwardpullback -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; simp_all, by
  unfold claim5; intro C _ X Y f S hS T hT U hU V hV h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨_, S⟩ := S; replace hS := hS.symm; subst hS; obtain ⟨_, T⟩ := T; replace hT := hT.symm; subst hT; have e : JFSievePullbackOf ⟨X, S⟩ f = ⟨Y, S.pullback f⟩ := dite_eq_left rfl; delta JFSievePullbackOf at e; have e2 : JFSievePushforwardOf ⟨Y, T⟩ f = ⟨X, T.pushforward f⟩ := dite_eq_left rfl; delta JFSievePushforwardOf at e2; rw [e, e2]; exact ⟨fun ⟨_, h⟩ => ⟨rfl, (CategoryTheory.Sieve.galoisConnection f _ _).1 h⟩, fun ⟨_, h⟩ => ⟨rfl, (CategoryTheory.Sieve.galoisConnection f _ _).2 h⟩⟩⟩
/- presievepushforward -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; intros; simp_all, by
  unfold claim6; intro C _ X Y f Z g R hR P hP h; obtain ⟨rfl, h⟩ := h; obtain ⟨_, R⟩ := R; replace hR := hR.symm; subst hR; obtain ⟨_, h⟩ := h; have e : JFPresievePushforwardOf ⟨Y, R⟩ f = ⟨X, R.pushforward f⟩ := dite_eq_left rfl; delta JFPresievePushforwardOf at e; rw [e]; exact ⟨rfl, CategoryTheory.Presieve.pushforward_apply_comp h⟩⟩
/- pairwisepullbacks -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro C _ X Y f Z g R hR P hP h; have := h; exact ⟨fun _ _ => inferInstance⟩⟩
/- objectssieve -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, _, ⟨CategoryTheory.CategoryStruct.id _⟩⟩⟩

end GapSortJF51.Proofs
