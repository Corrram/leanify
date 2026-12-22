import GapRelJC3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapRelJC3.Proofs
open GapRelJC3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X U A B h k; obtain ⟨x, hx⟩ := k; obtain ⟨y, hy, _⟩ := h.1 hx; exact ⟨y, hy⟩⟩

theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; assumption, by
  unfold claim1; intro X T U A N n hn V h; have e : JCRel V = Dynamics.dynEntourage T (JCRel U) ⌊n⌋₊ := Set.ext fun p => h p.1 p.2
  rw [e]; rfl⟩

theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; exact ⟨by assumption, by assumption⟩, by
  unfold claim2; intro n hn X T U A B h; exact le_iInf₂ fun s hs => iInf₂_le s fun x hx => hs (h x hx)⟩

theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intros; exact ⟨by assumption, by assumption⟩, by
  unfold claim3; intro n hn X T U A B h; exact iSup₂_le fun s hs => le_iSup₂ (f := fun (s : Finset X) (_ : Dynamics.IsDynNetIn T B (JCRel U) ⌊n⌋₊ s) => (s.card : ℕ∞)) s ⟨fun x hx => h x (hs.1 hx), hs.2⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro n hn X T U A N h; exact h.1⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X T U A; exact Dynamics.coverEntropyInfEntourage_le_coverEntropyEntourage T A _⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X T U A; exact Dynamics.netEntropyInfEntourage_le_netEntropyEntourage T A _⟩

end GapRelJC3.Proofs
