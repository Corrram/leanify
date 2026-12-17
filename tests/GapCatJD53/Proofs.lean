import GapCatJD53.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD53.Proofs
open GapCatJD53 Leanify.Types CategoryTheory

theorem arrEq {D : Type} [Leanify.Types.SmallCategory D] {X Y : D} {f g : X ⟶ Y} (h : (⟨X, Y, f⟩ : ArrowsOf D) = ⟨X, Y, g⟩) : f = g := by
  cases h; rfl
theorem c2 {C : Type} [Leanify.Types.SmallCategory C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : JDChain2Of f g = ⟨2, ComposableArrows.mk₂ f g⟩ := by
  rw [JDChain2Of, dite_eq_left rfl]; simp
section
variable {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] {F : UFunctorOf C D} {G : UFunctorOf D C}
theorem monmult (T : Monad C) (X : C) : Epi (T.μ.app X) := by
  have : IsSplitEpi (T.μ.app X) := ⟨⟨⟨T.η.app _, T.left_unit X⟩⟩⟩
  infer_instance
theorem commult (T : Comonad C) (X : C) : Mono (T.δ.app X) := by
  have : IsSplitMono (T.δ.app X) := ⟨⟨⟨T.ε.app _, T.left_counit X⟩⟩⟩
  infer_instance
theorem monff (h : F ⊣ G) (hF : F.FullyFaithful) (X : C) : IsIso (h.toMonad.η.app X) := by
  have := hF.full; have := hF.faithful; exact (inferInstance : IsIso (h.unit.app X))
theorem monid (h : F ⊣ G) (hG : G.FullyFaithful) (X : C) : IsIso (h.toMonad.μ.app X) := by
  have := hG.full; have := hG.faithful; exact (inferInstance : IsIso (G.map (h.counit.app (F.obj X))))
theorem comff (h : F ⊣ G) (hF : G.FullyFaithful) (X : D) : IsIso (h.toComonad.ε.app X) := by
  have := hF.full; have := hF.faithful; exact (inferInstance : IsIso (h.counit.app X))
theorem comid (h : F ⊣ G) (hG : F.FullyFaithful) (X : D) : IsIso (h.toComonad.δ.app X) := by
  have := hG.full; have := hG.faithful; exact (inferInstance : IsIso (F.map (h.unit.app (G.obj X))))
end
/- monadmult -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ T X F h
  exact monmult T X⟩
/- monadlaw -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro C _ T X F Y Z f g S h0 h1 h2; subst h0; cases h1; exact (congrArg (fun k : ArrowsOf C => k.1) h2).symm, by
  unfold claim1
  intro C _ T X F Y Z f g S h0 h1 h2 hS
  subst h0
  cases h1
  cases h2
  have e : S = ⟨2, ComposableArrows.mk₂ (T.map (T.η.app X)) (T.μ.app X)⟩ := hS.trans (c2 _ _)
  subst e
  exact congrArg (fun k => (⟨_, _, k⟩ : ArrowsOf C)) (T.right_unit X)⟩
/- monadadjfun -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ D _ F G T X h
  obtain ⟨h, rfl⟩ := h
  rfl⟩
/- monadadjff -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ D _ F G T X h hF
  obtain ⟨h, rfl⟩ := h
  exact monff h hF.some X⟩
/- monadadjidem -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ D _ F G T X h hF
  obtain ⟨h, rfl⟩ := h
  exact monid h hF.some X⟩
/- comonadmult -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C _ T X F h
  exact commult T X⟩
/- comonadlaw -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; intro C _ T X F Y Z f g S h0 h1 h2; subst h0; cases h1; exact congrArg (fun k : ArrowsOf C => k.2.1) h2, by
  unfold claim6
  intro C _ T X F Y Z f g S h0 h1 h2 hS
  subst h0
  cases h1
  cases h2
  have e : S = ⟨2, ComposableArrows.mk₂ (T.δ.app X) (T.map (T.ε.app X))⟩ := hS.trans (c2 _ _)
  subst e
  exact congrArg (fun k => (⟨_, _, k⟩ : ArrowsOf C)) (T.right_counit X)⟩
/- comonadadjfun -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro C _ D _ F G T X h
  obtain ⟨h, rfl⟩ := h
  rfl⟩
/- comonadadjff -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro C _ D _ F G T X h hF
  obtain ⟨h, rfl⟩ := h
  exact comff h hF.some X⟩
/- comonadadjidem -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro C _ D _ F G T X h hF
  obtain ⟨h, rfl⟩ := h
  exact comid h hF.some X⟩

end GapCatJD53.Proofs
