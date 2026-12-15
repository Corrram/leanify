import GapDeviceVA7.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes (or about a scheme of Mathlib), so its
statement is Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceVA7.Proofs
open GapDeviceVA7 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ E _ _ F _ _ D f x hx A hA h
  have hs := h.choose_spec
  rw [hA, dite_eq_left h]
  have hd : x ∈ h.choose.domain := by rw [← SetLike.mem_coe, hs.1]; exact hx
  rw [SetLike.mem_coe, show x = ((⟨x, hd⟩ : h.choose.domain) : E) from rfl, LinearPMap.coe_mem_ker_iff]
  rw [hs.2]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ _ F _ _ _ D T x _ ⟨S, h, k, _⟩; exact ⟨S, h, k⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ _ F _ _ _ D T x hx C hC h
  rw [hC, dite_eq_left h]
  exact h.choose.le_closure.1 (by rw [← SetLike.mem_coe, h.choose_spec.1]; exact hx)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ _ _ F _ _ _ D T x hx C hC S ⟨h, hS⟩
  have hd : x ∈ h.choose.domain := by rw [← SetLike.mem_coe, h.choose_spec.1]; exact hx
  have hc : x ∈ h.choose.closure.domain := h.choose.le_closure.1 hd
  rw [hS]; beta_reduce; rw [dite_eq_left h, dite_eq_left hc]
  rw [← h.choose.le_closure.2 (x := ⟨x, hd⟩) (y := ⟨x, hc⟩) rfl]
  exact h.choose_spec.2 ⟨x, hd⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro E _ _ _ F _ _ _ D T x hx C hC S A hA U hU y hy ⟨hD, h⟩
  have hd : x ∈ h.choose.domain := by rw [← SetLike.mem_coe, h.choose_spec.1]; exact hx
  have hy' : y ∈ h.choose.adjoint.domain := by rw [hU, dite_eq_left h] at hy; exact hy
  rw [hA, dite_eq_left h, dite_eq_left hy']
  have hD' : Dense (h.choose.domain : Set E) := by rw [h.choose_spec.1]; exact hD
  have := LinearPMap.adjoint_isFormalAdjoint hD' ⟨y, hy'⟩ ⟨x, hd⟩
  rw [this]; rw [h.choose_spec.2]⟩

end GapDeviceVA7.Proofs
