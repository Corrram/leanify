import GapMatroidJC3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapMatroidJC3.Proofs
open GapMatroidJC3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X M hM e; exact ⟨fun h => h.1, fun h => ⟨h, by rw [hM]; trivial⟩⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X M hM N h; have mi : ∀ {N M : Matroid X}, N.IsRestriction M → N.IsMinor M := by rintro N M ⟨R, hR, rfl⟩; exact ⟨∅, M.E \ R, by rw [Matroid.contract_empty, Matroid.delete_compl hR]⟩
  exact mi h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X M hM N h; have mi : ∀ {N M : Matroid X}, N.IsRestriction M → N.IsMinor M := by rintro N M ⟨R, hR, rfl⟩; exact ⟨∅, M.E \ R, by rw [Matroid.contract_empty, Matroid.delete_compl hR]⟩
  have h : Matroid.IsStrictRestriction N M := h
  exact ⟨mi h.1, fun l => h.2 (by rw [(mi h.1).antisymm l]; exact Matroid.IsRestriction.refl)⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X M hM I hI h; have := h; exact hI.finite⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ M hM; exact ⟨Set.toFinite _⟩⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X M hM h; have := h; exact inferInstance⟩

end GapMatroidJC3.Proofs
