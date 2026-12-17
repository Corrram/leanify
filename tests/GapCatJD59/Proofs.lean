import GapCatJD59.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD59.Proofs
open GapCatJD59 Leanify.Types CategoryTheory

theorem arrEq {D : Type} [Leanify.Types.SmallCategory D] {X Y : D} {f g : X ⟶ Y} (h : (⟨X, Y, f⟩ : ArrowsOf D) = ⟨X, Y, g⟩) : f = g := by
  cases h; rfl
section
variable {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] {X Y Z W : C}
theorem c2 (f : X ⟶ Y) (g : Y ⟶ Z) : JDChain2Of f g = ⟨2, ComposableArrows.mk₂ f g⟩ := by
  rw [JDChain2Of, dite_eq_left rfl]; simp
theorem chaincomp (f : X ⟶ Y) (g : Y ⟶ Z) (S : JDChainOf C) (h : S = JDChain2Of f g) : (⟨_, _, JDChainCompOf S⟩ : ArrowsOf C) = ⟨_, _, f ≫ g⟩ := by
  rw [c2] at h; subst h; rfl
theorem chainmid (f : X ⟶ Y) (g : Y ⟶ Z) (S : JDChainOf C) (h : S = JDChain2Of f g) : JDChainObjOf S 1 = Y := by
  rw [c2] at h; subst h; simp [JDChainObjOf]
theorem chaintail (f : X ⟶ Y) (g : Y ⟶ Z) (S : JDChainOf C) (h : S = JDChain2Of f g) : JDChainTailOf S = JDChain1Of g := by
  rw [c2] at h; subst h; rfl
theorem chaininit (f : X ⟶ Y) (g : Y ⟶ Z) (S : JDChainOf C) (h : S = JDChain2Of f g) : JDChainInitOf S = JDChain1Of f := by
  rw [c2] at h; subst h; refine congrArg (Sigma.mk 1) (ComposableArrows.ext₁ rfl rfl ?_)
  exact (by simp : f = 𝟙 _ ≫ f ≫ 𝟙 _)
theorem chainfirst (S : JDChainOf C) : JDChainObjOf S 0 = JDChainFirstOf S := by simp [JDChainObjOf]; rfl
theorem chaincons (f : X ⟶ Y) (S T : JDChainOf C) (h : Y = JDChainFirstOf S) (hT : T = JDChainConsOf S f) : JDChainTailOf T = S := by
  subst h; rw [JDChainConsOf, dite_eq_left rfl] at hT; subst hT; rfl
theorem chainwhole (n : ℕ) (S : JDChainOf C) (h : S.1 = n) : (⟨_, _, JDChainCompOf S⟩ : ArrowsOf C) = ⟨_, _, JDChainMapOf S 0 n⟩ := by
  obtain ⟨m, S⟩ := S; dsimp at h; subst h
  have e0 : (⟨min ⌊(min (0:ℝ) m)⌋₊ m, by omega⟩ : Fin (m + 1)) = 0 := by ext; simp
  have e1 : (⟨min ⌊(m:ℝ)⌋₊ m, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp
  have key : ∀ (i j : Fin (m+1)) (hi : i = 0) (hj : j = Fin.last m) (a : i ⟶ j), (⟨_, _, JDChainCompOf ⟨m, S⟩⟩ : ArrowsOf C) = ⟨_, _, S.map a⟩ := by
    intro i j hi hj a; subst hi hj; rfl
  exact key _ _ e0 e1 _
theorem chainim (F : UFunctorOf C D) (f : X ⟶ Y) (S : JDChainOf C) (h : (⟨_, _, f⟩ : ArrowsOf C) = ⟨_, _, JDChainCompOf S⟩) : (⟨_, _, JDChainCompOf (JDChainImageOf S F)⟩ : ArrowsOf D) = ⟨_, _, F.map f⟩ := by
  cases h; rfl
end
/- chaincomp -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; rfl, by
  unfold claim0
  intro C _ X Y Z f g S h
  exact chaincomp f g S h⟩
/- chainlen -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; rfl, by
  unfold claim1
  intro C _ X Y Z f g S h
  rw [h.trans (c2 f g)]
  norm_num⟩
/- chainmid -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro C _ X Y Z f g S; refine ⟨rfl, fun h => ?_⟩; have h : S.1 = 2 := congrArg Sigma.fst (h.trans (c2 _ _)); exact ⟨⟨1, by norm_num⟩, by rw [h]; norm_num⟩, by
  unfold claim2
  intro C _ X Y Z f g S h
  exact chainmid f g S h⟩
/- chaintail -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro C _ X Y Z f g S; refine ⟨rfl, fun h => ?_⟩; have h : S.1 = 2 := congrArg Sigma.fst (h.trans (c2 _ _)); rw [h]; norm_num, by
  unfold claim3
  intro C _ X Y Z f g S h
  exact chaintail f g S h⟩
/- chaininit -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intro C _ X Y Z f g S; refine ⟨rfl, fun h => ?_⟩; have h : S.1 = 2 := congrArg Sigma.fst (h.trans (c2 _ _)); rw [h]; norm_num, by
  unfold claim4
  intro C _ X Y Z f g S h
  exact chaininit f g S h⟩
/- chainfirst -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intro C _ X Y f S; exact ⟨⟨0, by norm_num⟩, by positivity⟩, by
  unfold claim5
  intro C _ X Y f S
  exact chainfirst S⟩
/- chaincons -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; intro C _ X Y f S T h; refine ⟨h, fun hT => ?_⟩; rw [hT, dite_eq_left h]; push_cast; exact le_add_of_nonneg_left (Nat.cast_nonneg _), by
  unfold claim6
  intro C _ X Y f S T h hT
  exact chaincons f S T h hT⟩
/- chainwhole -/
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intro n hn C _ X Y f S T h hS; exact ⟨⟨hn, by rw [← hS]; positivity, hS.ge⟩, ⟨0, by norm_num⟩⟩, by
  unfold claim7
  intro n hn C _ X Y f S T h hS
  subst hS
  exact chainwhole _ S rfl⟩
/- chainim -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro C _ D _ F X Y f S h
  exact chainim F f S h⟩

end GapCatJD59.Proofs
