import GapFormalCoproducts.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFormalCoproducts.Proofs
open GapFormalCoproducts Leanify.Types CategoryTheory

section
variable {C : Type} [Leanify.Types.SmallCategory C]

theorem singleIso {X Y : C} (h : Nonempty (X ≅ Y)) :
    JFFormalIsoOf (JFFormalSingletonOf Y) (JFFormalSingletonOf X) :=
  ⟨(Limits.FormalCoproduct.incl C).mapIso h.some⟩

theorem singleHom {X : C} {U : JFFormalSumOf C} (h : JFFormalSummandOf U X) :
    JFFormalHomOf U (JFFormalSingletonOf X) := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨Limits.FormalCoproduct.Hom.fromIncl i (𝟙 _)⟩
end


theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ X Y U V h1 h2 hi
  subst U V
  exact singleIso hi⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ X U V h
  obtain ⟨hx,rfl⟩ := h
  exact singleHom hx⟩

end GapFormalCoproducts.Proofs
