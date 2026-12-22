import GapSortJF81.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF81.Proofs
open GapSortJF81 Leanify.Types CategoryTheory AlgebraicGeometry

/- pointplusinfinity -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro K _ W P hP Q hQ; obtain ⟨_, P⟩ := P; replace hP := hP.symm; subst hP; obtain ⟨_, Q⟩ := Q; replace hQ := hQ.symm; subst hQ; exact fun _ => rfl, by
  unfold claim0; intro K _ W P hP Q hQ h; classical
  subst h; obtain ⟨_, P⟩ := P; replace hP := hP.symm; subst hP; have e : JFRationalPointSumOf ⟨W, P⟩ ⟨W, .zero⟩ = ⟨W, (P : WeierstrassCurve.Affine.Point W) + .zero⟩ := dite_eq_left rfl; delta JFRationalPointSumOf at e; rw [e]; exact congrArg (Sigma.mk W) (add_zero P)⟩
/- pointplusinverse -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro K _ W P hP Q hQ; obtain ⟨_, P⟩ := P; replace hP := hP.symm; subst hP; obtain ⟨_, Q⟩ := Q; replace hQ := hQ.symm; subst hQ; exact fun _ => rfl, by
  unfold claim1; intro K _ W P hP Q hQ h; classical
  subst h; obtain ⟨_, P⟩ := P; replace hP := hP.symm; subst hP; have e : JFRationalPointSumOf ⟨W, P⟩ ⟨W, WeierstrassCurve.Affine.Point.neg P⟩ = ⟨W, (P : WeierstrassCurve.Affine.Point W) + WeierstrassCurve.Affine.Point.neg P⟩ := dite_eq_left rfl; delta JFRationalPointSumOf at e; rw [e]; exact congrArg (Sigma.mk W) (add_neg_cancel P)⟩
/- inverseinverse -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ W P hP Q hQ h; classical
  subst h; obtain ⟨_, P⟩ := P; replace hP := hP.symm; subst hP; exact congrArg (Sigma.mk W) (neg_neg P).symm⟩
/- pointscommute -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro K _ W P hP Q hQ; obtain ⟨_, P⟩ := P; replace hP := hP.symm; subst hP; obtain ⟨_, Q⟩ := Q; replace hQ := hQ.symm; subst hQ; exact ⟨rfl, rfl⟩, by
  unfold claim3; intro K _ W P hP Q hQ; classical
  obtain ⟨_, P⟩ := P; replace hP := hP.symm; subst hP; obtain ⟨_, Q⟩ := Q; replace hQ := hQ.symm; subst hQ; have e : JFRationalPointSumOf ⟨W, P⟩ ⟨W, Q⟩ = ⟨W, (P : WeierstrassCurve.Affine.Point W) + Q⟩ := dite_eq_left rfl; delta JFRationalPointSumOf at e; rw [e]; have e2 : JFRationalPointSumOf ⟨W, Q⟩ ⟨W, P⟩ = ⟨W, (Q : WeierstrassCurve.Affine.Point W) + P⟩ := dite_eq_left rfl; delta JFRationalPointSumOf at e2; rw [e2]; exact congrArg (Sigma.mk W) (add_comm P Q)⟩
/- classinjective -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro K _ W P hP Q hQ h; classical
  obtain ⟨_, P⟩ := P; replace hP := hP.symm; subst hP; obtain ⟨_, Q⟩ := Q; replace hQ := hQ.symm; subst hQ; exact congrArg (Sigma.mk W) (WeierstrassCurve.Affine.Point.toClass_injective (Additive.toMul.injective (eq_of_heq (Sigma.mk.inj h).2)))⟩
/- infinityclass -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro K _ W P hP Q hQ h; classical
  subst h; exact congrArg (Sigma.mk W) (congrArg Additive.toMul (WeierstrassCurve.Affine.Point.toClass_zero (W := W)))⟩
/- pointcases -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; intro K _ W P hP h p hp; exact hp, by
  unfold claim6; intro K _ W P hP h; obtain ⟨_, P⟩ := P; replace hP := hP.symm; subst hP; rcases P with _ | ⟨x, y, hp⟩
  · exact absurd rfl h
  · exact ⟨(x, y), hp, Eq.symm (dite_eq_left (c := WeierstrassCurve.Affine.Nonsingular W (x, y).1 (x, y).2) hp)⟩⟩
/- cancel -/
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intro K _ W P hP Q hQ S hS; obtain ⟨_, P⟩ := P; replace hP := hP.symm; subst hP; obtain ⟨_, Q⟩ := Q; replace hQ := hQ.symm; subst hQ; obtain ⟨_, S⟩ := S; replace hS := hS.symm; subst hS; exact ⟨rfl, rfl⟩, by
  unfold claim7; intro K _ W P hP Q hQ S hS h; classical
  obtain ⟨_, P⟩ := P; replace hP := hP.symm; subst hP; obtain ⟨_, Q⟩ := Q; replace hQ := hQ.symm; subst hQ; obtain ⟨_, S⟩ := S; replace hS := hS.symm; subst hS; have e : JFRationalPointSumOf ⟨W, P⟩ ⟨W, Q⟩ = ⟨W, (P : WeierstrassCurve.Affine.Point W) + Q⟩ := dite_eq_left rfl; delta JFRationalPointSumOf at e; have e2 : JFRationalPointSumOf ⟨W, P⟩ ⟨W, S⟩ = ⟨W, (P : WeierstrassCurve.Affine.Point W) + S⟩ := dite_eq_left rfl; delta JFRationalPointSumOf at e2; rw [e, e2] at h; exact congrArg (Sigma.mk W) (add_left_cancel (eq_of_heq (Sigma.mk.inj h).2))⟩
/- basechangeinjective -/
theorem proof8 : obligation8 := ⟨by unfold meaningful8; intro L _ K _ f hf; intros; exact ⟨hf, hf⟩, by
  unfold claim8; intro L _ K _ f hf W P hP Q hQ h; obtain ⟨_, P⟩ := P; replace hP := hP.symm; subst hP; obtain ⟨_, Q⟩ := Q; replace hQ := hQ.symm; subst hQ; have hd : ∃ g : K →+* L, ⇑g = f := hf; have e : ∀ P : WeierstrassCurve.Affine.Point W, JFRationalPointBaseChangeOf ⟨W, P⟩ f = _ := fun P => dite_eq_left hd
  replace h := (e P).symm.trans (h.trans (e Q)); replace h := eq_of_heq (Sigma.mk.inj h).2
  rcases P with _ | ⟨x, y, hp⟩ <;> rcases Q with _ | ⟨x2, y2, hq⟩
  · rfl
  · cases h
  · cases h
  · obtain ⟨h1, h2⟩ := WeierstrassCurve.Affine.Point.some.inj h; replace h1 := hd.choose.injective h1; replace h2 := hd.choose.injective h2; subst h1; subst h2; rfl⟩

end GapSortJF81.Proofs
