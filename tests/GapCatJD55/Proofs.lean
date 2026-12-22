import GapCatJD55.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD55.Proofs
open GapCatJD55 Leanify.Types CategoryTheory

theorem arrEq {D : Type} [Leanify.Types.SmallCategory D] {X Y : D} {f g : X ⟶ Y} (h : (⟨X, Y, f⟩ : ArrowsOf D) = ⟨X, Y, g⟩) : f = g := by
  cases h; rfl
section
variable {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D]
theorem comExt (S T : Comonad C) (h : S.toFunctor = T.toFunctor) (h1 : HEq S.ε T.ε) (h2 : HEq S.δ T.δ) : S = T := by
  cases S; cases T; dsimp at h; subst h; cases h1; cases h2; rfl
theorem coemmonad (T : Comonad C) : T = (Comonad.adj T).toComonad :=
  comExt _ _ rfl (heq_of_eq (by ext X; simp [Adjunction.toComonad])) (heq_of_eq (by
    ext X; simp [Adjunction.toComonad]; rfl))
end
/- coemadj -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ T L U hL hU
  subst hL hU
  exact ⟨Comonad.adj T⟩⟩
/- coemcomp -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ T L U hL hU
  subst hL hU
  rfl⟩
/- coemmonad -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ T L U hL hU
  subst hL hU
  exact ⟨Comonad.adj T, coemmonad T⟩⟩
/- coemcons -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ T L U hL hU
  subst hL hU
  exact ⟨(inferInstance : (Comonad.forget T).Faithful), (inferInstance : (Comonad.forget T).ReflectsIsomorphisms)⟩⟩
/- coemlaw -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ T P X Y a e ha he
  cases ha
  cases he
  exact P.counit⟩

end GapCatJD55.Proofs
