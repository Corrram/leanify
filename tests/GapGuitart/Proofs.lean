import GapGuitart.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGuitart.Proofs
open GapGuitart Leanify.Types CategoryTheory

theorem square_exact {K A B T : Type} [Leanify.Types.SmallCategory K] [Leanify.Types.SmallCategory A]
    [Leanify.Types.SmallCategory B] [Leanify.Types.SmallCategory T]
    (F : UFunctorOf A T) (G : UFunctorOf B T) (P : UFunctorOf K A) (Q : UFunctorOf K B)
    (U V : UFunctorOf K T) (α : U ⟶ V) (h : U = P ⋙ F ∧ V = Q ⋙ G)
    (he : Q.IsEquivalence ∧ F.IsEquivalence ∧ IsIso α) : JFGuitartSquareOf P G Q F α := by
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨hq,hf,ha⟩ := he
  refine ⟨TwoSquare.mk P Q F G α, rfl, ?_⟩
  have : IsIso (TwoSquare.mk P Q F G α).natTrans := ha
  infer_instance

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ A _ B _ T _ F G P Q U V α hu hv hq hf ha
  exact square_exact F G P Q U V α ⟨hu,hv⟩ ⟨hq,hf,ha⟩⟩

end GapGuitart.Proofs
