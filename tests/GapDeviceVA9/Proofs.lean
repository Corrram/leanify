import GapDeviceVA9.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes (or about a scheme of Mathlib), so its
statement is Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceVA9.Proofs
open GapDeviceVA9 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ S _ _ T _ _ p a _ i _ x g hg
  rw [hg]; split_ifs with h
  · exact map_zero _
  · rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ S _ _ T _ _ p a ha i _ x g _ c hc e he
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hc
  have h : ∃ (h : IsAdjoinRoot S p) (k : IsAdjoinRoot T p), h.root = a ∧ k.root = c := ⟨u, v, hu, hv⟩
  rw [he, dite_eq_left h]
  have s := h.choose_spec.choose_spec
  exact (congrArg _ s.1.symm).trans ((IsAdjoinRoot.algEquiv_root _ _).trans s.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ S _ _ T _ _ p a _ i _ x g _ c _ e _ n _ r hr
  rw [hr]; split_ifs with h
  · rw [map_zero]; rfl
  · rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro G _ _ _ _ _ _ f ⟨⟨φ, hφ⟩, hb⟩ hh
  subst hφ
  have h : ∃ e : G ≃ₜ* G, ⇑e = φ :=
    ⟨{ MulEquiv.ofBijective φ hb with
        continuous_toFun := hh.continuous
        continuous_invFun := (hh.homeomorph φ).symm.continuous.congr fun x => by
          apply hb.1
          exact ((hh.homeomorph φ).apply_symm_apply x).trans ((MulEquiv.ofBijective φ hb).apply_symm_apply x).symm }, rfl⟩
  rw [dite_eq_left h]
  exact_mod_cast MeasureTheory.mulEquivHaarChar_pos h.choose⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro A _ _ _ _ _ _ f ⟨⟨φ, hφ⟩, hb⟩ hh
  subst hφ
  have h : ∃ e : A ≃ₜ+ A, ⇑e = φ :=
    ⟨{ AddEquiv.ofBijective φ hb with
        continuous_toFun := hh.continuous
        continuous_invFun := (hh.homeomorph φ).symm.continuous.congr fun x => by
          apply hb.1
          exact ((hh.homeomorph φ).apply_symm_apply x).trans ((AddEquiv.ofBijective φ hb).apply_symm_apply x).symm }, rfl⟩
  rw [dite_eq_left h]
  exact_mod_cast MeasureTheory.addEquivAddHaarChar_pos h.choose⟩

end GapDeviceVA9.Proofs
