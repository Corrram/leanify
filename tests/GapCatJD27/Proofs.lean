import GapCatJD27.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD27.Proofs
open GapCatJD27 Leanify.Types CategoryTheory

theorem kar_compl {C : Type} [Category.{0} C] [Preadditive C] (P : Idempotents.Karoubi C) : P.complement.complement = P := by
  cases P with | mk X p h => simp only [Idempotents.Karoubi.complement]; congr 1; exact sub_sub_cancel _ _
theorem kar_compl_zero {C : Type} [Category.{0} C] [Preadditive C] (P : Idempotents.Karoubi C) (h : Mono P.p) : Nonempty (Limits.IsInitial P.complement) := by
  have e : P.p = 𝟙 P.X := by rw [← cancel_mono P.p, P.idem, Category.id_comp]
  have h0 : P.complement.p = 0 := by
    change 𝟙 P.X - P.p = 0
    rw [e]; exact sub_self _
  have hz : ∀ (Y : Idempotents.Karoubi C) (m : P.complement ⟶ Y), m.f = 0 := fun Y m => by
    have q := m.comm
    rw [h0, Limits.zero_comp] at q
    exact q.symm
  refine ⟨Limits.IsInitial.ofUniqueHom (fun Y => ⟨0, by rw [Limits.zero_comp, Limits.comp_zero]⟩) (fun Y m => ?_)⟩
  ext
  exact hz Y m
/- karcompl -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ P Q h
  subst h
  exact kar_compl P⟩
/- karcomplzero -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ P Q ⟨h, e⟩
  subst e
  exact kar_compl_zero P h⟩
/- pathsone -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ W X Y f
  exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩⟩

end GapCatJD27.Proofs
