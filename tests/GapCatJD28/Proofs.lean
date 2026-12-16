import GapCatJD28.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD28.Proofs
open GapCatJD28 Leanify.Types CategoryTheory

/- gluepi -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ _ _ _ _ G _ _ _
  exact (inferInstanceAs (Epi (GlueData.π G)))⟩
/- glued -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; infer_instance, by
  unfold claim1
  intro C _ _ D _ _ F G H X Y h1 h2 ⟨h3, h4, h5⟩
  have h : ∀ i j k, Limits.PreservesLimit (Limits.cospan (G.f i j) (G.f i k)) F := fun _ _ _ => inferInstance
  rw [dite_eq_left h] at h3
  subst h3 h4 h5
  exact ⟨GlueData.gluedIso G F⟩⟩
/- gluedsum -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; infer_instance, by
  unfold claim2
  intro C _ _ D _ _ F G H X Y h1 h2 ⟨h3, h4, h5⟩
  have h : ∀ i j k, Limits.PreservesLimit (Limits.cospan (G.f i j) (G.f i k)) F := fun _ _ _ => inferInstance
  rw [dite_eq_left h] at h3
  subst h3 h4 h5
  exact ⟨Limits.PreservesCoproduct.iso F G.U⟩⟩

end GapCatJD28.Proofs
