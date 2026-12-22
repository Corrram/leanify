import GapCatJD54.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD54.Proofs
open GapCatJD54 Leanify.Types CategoryTheory

theorem arrEq {D : Type} [Leanify.Types.SmallCategory D] {X Y : D} {f g : X ⟶ Y} (h : (⟨X, Y, f⟩ : ArrowsOf D) = ⟨X, Y, g⟩) : f = g := by
  cases h; rfl
section
variable {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] {F : UFunctorOf C D} {G : UFunctorOf D C}
theorem monExt (S T : Monad C) (h : S.toFunctor = T.toFunctor) (h1 : HEq S.η T.η) (h2 : HEq S.μ T.μ) : S = T := by
  cases S; cases T; dsimp at h; subst h; cases h1; cases h2; rfl
theorem emmonad (T : Monad C) : T = (Monad.adj T).toMonad :=
  monExt _ _ rfl (heq_of_eq (by ext X; exact (congrArg (fun k => NatTrans.app k X) T.adj_unit).symm)) (heq_of_eq (by
    ext X; simp [Adjunction.toMonad]; rfl))
theorem compmonadic (h : F ⊣ G) (T : Monad C) (e : T = h.toMonad) (K : UFunctorOf D (Monad.Algebra T))
   (hK : CategoryTheory.Functor.comp K (𝟭 _) = CategoryTheory.Functor.comp (CategoryTheory.Monad.comparison h) (CategoryTheory.Monad.algebraFunctorOfMonadHom (CategoryTheory.eqToHom e))) (hh : K.IsEquivalence) : Nonempty (MonadicRightAdjoint G) := by
  subst e
  have : (Monad.comparison h).IsEquivalence := by
    have e : Monad.algebraFunctorOfMonadHom (CategoryTheory.eqToHom (rfl : h.toMonad = h.toMonad)) ≅ 𝟭 _ := (Monad.algebraFunctorOfMonadHomEq rfl) ≪≫ Monad.algebraFunctorOfMonadHomId
    have e2 : K ≅ Monad.comparison h := K.rightUnitor.symm ≪≫ eqToIso hK ≪≫ Functor.isoWhiskerLeft _ e ≪≫ Functor.rightUnitor _
    exact Functor.isEquivalence_of_iso e2
  exact ⟨⟨F, h, this⟩⟩
theorem compcomp (h : F ⊣ G) (T : Monad C) (e : T = h.toMonad) (K : UFunctorOf D (Monad.Algebra T))
   (hK : CategoryTheory.Functor.comp K (𝟭 _) = CategoryTheory.Functor.comp (CategoryTheory.Monad.comparison h) (CategoryTheory.Monad.algebraFunctorOfMonadHom (CategoryTheory.eqToHom e))) : G = K ⋙ Monad.forget T := by
  subst e
  have : K ⋙ Monad.forget _ = (K ⋙ 𝟭 _) ⋙ Monad.forget _ := rfl
  rw [this, hK]; rfl
end
/- emadj -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ T L U hL hU
  subst hL hU
  exact ⟨Monad.adj T⟩⟩
/- emcomp -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ T L U hL hU
  subst hL hU
  rfl⟩
/- emmonad -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ T L U hL hU
  subst hL hU
  exact ⟨Monad.adj T, emmonad T⟩⟩
/- emcons -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ T L U hL hU
  subst hL hU
  exact ⟨(inferInstance : (Monad.forget T).Faithful), (inferInstance : (Monad.forget T).ReflectsIsomorphisms)⟩⟩
/- emlaw -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ T P X Y a e ha he
  cases ha
  cases he
  exact P.unit⟩

end GapCatJD54.Proofs
