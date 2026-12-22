import GapSortJF52.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF52.Proofs
open GapSortJF52 Leanify.Types CategoryTheory AlgebraicGeometry

/- imageinverse -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; simp_all, by
  unfold claim0; intro C _ D _ F X Y S hS T hT U hU V hV e h; obtain ⟨rfl, rfl⟩ := h; subst e; obtain ⟨_, S⟩ := S; replace hS := hS.symm; subst hS; obtain ⟨_, T⟩ := T; replace hT := hT.symm; subst hT; have e : JFSieveInverseImageOf F X ⟨F.obj X, T⟩ = ⟨X, T.functorPullback F⟩ := dite_eq_left rfl; delta JFSieveInverseImageOf at e; rw [e]; exact ⟨fun ⟨_, h⟩ => ⟨rfl, (CategoryTheory.Sieve.functor_galoisConnection F X _ _).1 h⟩, fun ⟨_, h⟩ => ⟨rfl, (CategoryTheory.Sieve.functor_galoisConnection F X _ _).2 h⟩⟩⟩
/- imagepresieve -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ D _ F X S hS R hR h; subst h; obtain ⟨_, R⟩ := R; replace hR := hR.symm; subst hR; exact congrArg (Sigma.mk _) (CategoryTheory.Sieve.generate_map_eq_functorPushforward F)⟩
/- closureclosed -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ X J S hS T hT U hU; exact J.close_isClosed _⟩
/- closureleast -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ X J S hS T hT U hU h; obtain ⟨_, S⟩ := S; replace hS := hS.symm; subst hS; obtain ⟨_, T⟩ := T; replace hT := hT.symm; subst hT; obtain ⟨h, _, h2⟩ := h; have h : T = J.close T := eq_of_heq (Sigma.mk.inj h).2; exact ⟨rfl, h ▸ J.monotone_close h2⟩⟩
/- closurecovering -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ X J S hS T hT U hU h; subst h; obtain ⟨_, S⟩ := S; replace hS := hS.symm; subst hS; exact ⟨fun h => congrArg (Sigma.mk _) ((J.close_eq_top_iff_mem S).2 h), fun h => (J.close_eq_top_iff_mem S).1 (eq_of_heq (Sigma.mk.inj h).2)⟩⟩
/- coveringlarger -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ X J S hS T hT U hU h; obtain ⟨_, S⟩ := S; replace hS := hS.symm; subst hS; obtain ⟨_, T⟩ := T; replace hT := hT.symm; subst hT; obtain ⟨h, _, h2⟩ := h; exact J.superset_covering h2 h⟩
/- saturation -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro C _ X K J S hS h; subst h; exact K.mem_toGrothendieck_iff.symm⟩

end GapSortJF52.Proofs
