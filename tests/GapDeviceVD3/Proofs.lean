import GapDeviceVD3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceVD3.Proofs
open GapDeviceVD3 Leanify.Types CategoryTheory

/- leftexactdata -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; exact h.2.1⟩
/- rightexactdata -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨⟨_, hF⟩, h⟩ := h; exact ⟨h, _, inferInstance⟩⟩
/- coproductfamily -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i X I Y f h; have : IsIso ((Limits.colimit.isColimit (Discrete.functor Y)).desc (Limits.Cofan.mk X f)) := h; exact ⟨Limits.IsColimit.ofPointIso (Limits.colimit.isColimit _)⟩⟩
/- biproductfamily -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i p q h; obtain ⟨b, h, h₁, h₂, ⟨hb⟩⟩ := h; subst h; obtain rfl : p = b.π := (by funext j; simpa using (h₁ j).symm); exact ⟨hb.isLimit⟩⟩

end GapDeviceVD3.Proofs
