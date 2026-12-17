import GapCatJD60.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD60.Proofs
open GapCatJD60 Leanify.Types CategoryTheory

theorem arrEq {D : Type} [Leanify.Types.SmallCategory D] {X Y : D} {f g : X ⟶ Y} (h : (⟨X, Y, f⟩ : ArrowsOf D) = ⟨X, Y, g⟩) : f = g := by
  cases h; rfl
section
variable {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] {X Y Z W : C}
theorem c2 (f : X ⟶ Y) (g : Y ⟶ Z) : JDChain2Of f g = ⟨2, ComposableArrows.mk₂ f g⟩ := by
  rw [JDChain2Of, dite_eq_left rfl]; simp
theorem c3 (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) : JDChain3Of f g h = ⟨3, ComposableArrows.mk₃ f g h⟩ := by
  rw [JDChain3Of, dite_eq_left ⟨rfl, rfl⟩]; simp
variable [Abelian C] [Abelian D]
theorem exactcomp (f : X ⟶ Y) (g : Y ⟶ Z) (S : JDChainOf C) (h : S = JDChain2Of f g) (e : JDChainExactOf S) : f ≫ g = 0 := by
  rw [c2] at h; subst h; exact e.toIsComplex.zero 0 (by simp)
theorem ex3 (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (e : (ComposableArrows.mk₃ f g h).Exact) :
   (∃ w : f ≫ g = 0, (ShortComplex.mk f g w).Exact) ∧ ∃ w : g ≫ h = 0, (ShortComplex.mk g h w).Exact := ⟨⟨_, e.exact 0⟩, ⟨_, e.exact 1⟩⟩
theorem exactepi (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) [Mono h] (S : JDChainOf C) (hS : S = JDChain3Of f g h) (e : JDChainExactOf S) : Epi f := by
  rw [c3] at hS; subst hS; obtain ⟨⟨w, e1⟩, ⟨w2, e2⟩⟩ := ex3 f g h e
  have : g = 0 := by rw [← cancel_mono h, w2, Limits.zero_comp]
  exact e1.epi_f this
theorem exactiso (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (hX : Limits.IsZero X) (hW : Limits.IsZero W) (S : JDChainOf C) (hS : S = JDChain3Of f g h) (e : JDChainExactOf S) : IsIso g := by
  rw [c3] at hS; subst hS; obtain ⟨⟨w, e1⟩, ⟨w2, e2⟩⟩ := ex3 f g h e
  have := e1.mono_g (hX.eq_of_src _ _)
  have := e2.epi_f (hW.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi g
theorem exactone (S : JDChainOf C) (h : (S.1 : ℝ) = 1) : JDChainExactOf S := by
  obtain ⟨m, S⟩ := S; have h : m = 1 := by exact_mod_cast h
  subst h; exact ComposableArrows.exact₁ S
theorem exacttail (S : JDChainOf C) (e : JDChainExactOf S) : JDChainExactOf (JDChainTailOf S) := by
  obtain ⟨_ | _ | m, S⟩ := S
  · exact e
  · exact ComposableArrows.exact₀ _
  · exact ComposableArrows.Exact.δ₀ (S := S) e
theorem exactinit (S : JDChainOf C) (e : JDChainExactOf S) : JDChainExactOf (JDChainInitOf S) := by
  obtain ⟨_ | _ | m, S⟩ := S
  · exact e
  · exact ComposableArrows.exact₀ _
  · exact ComposableArrows.Exact.δlast (S := S) e
theorem exactim (S : JDChainOf C) (F : UFunctorOf C D) [F.Additive] (h1 : Limits.PreservesFiniteLimits F) (h2 : Limits.PreservesFiniteColimits F) (e : JDChainExactOf S) : JDChainExactOf (JDChainImageOf S F) := by
  obtain ⟨m, S⟩ := S
  refine ⟨⟨fun i hi => ?_⟩, fun i hi => ?_⟩
  · exact (F.map_comp _ _).symm.trans ((congrArg F.map (e.toIsComplex.zero i hi)).trans (F.map_zero _ _))
  · exact (e.exact i hi).map F
end
/- exactcomp -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; rfl, by
  unfold claim0
  intro C _ _ X Y Z f g S h
  exact exactcomp f g S h.1 h.2⟩
/- exactepi -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; exact ⟨rfl, rfl⟩, by
  unfold claim1
  intro C _ _ X Y Z f g S W h hS
  obtain ⟨h1, h2, _⟩ := hS
  exact exactepi f g h S h1 h2⟩
/- exactiso -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; exact ⟨rfl, rfl⟩, by
  unfold claim2
  intro C _ _ X Y Z f g S _ _ W h hS
  obtain ⟨h1, h2, h3, h4⟩ := hS
  exact exactiso f g h h3 h4 S h1 h2⟩
/- exactone -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ _ S h
  exact exactone S h⟩
/- exacttail -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intro C _ _ S h _; exact h, by
  unfold claim4
  intro C _ _ S _ h
  exact exacttail S h⟩
/- exactinit -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intro C _ _ S h _; exact h, by
  unfold claim5
  intro C _ _ S _ h
  exact exactinit S h⟩
/- exactim -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro C _ _ D _ _ F S _ h e
  exact exactim S F h.1 h.2 e⟩

end GapCatJD60.Proofs
