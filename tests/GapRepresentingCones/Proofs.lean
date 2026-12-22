import GapRepresentingCones.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRepresentingCones.Proofs
open GapRepresentingCones Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c D d F h
  obtain ⟨_, L, _, ⟨t⟩⟩ := h
  exact ⟨L.pt, ⟨t.representableBy⟩⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c D d F h
  obtain ⟨X, ⟨e⟩⟩ := h
  have t := CategoryTheory.Limits.IsLimit.ofRepresentableBy e
  exact ⟨_, _, rfl, ⟨t⟩⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c D d F h
  obtain ⟨_, L, _, ⟨t⟩⟩ := h
  exact ⟨L.pt, ⟨t.corepresentableBy⟩⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c D d F h
  obtain ⟨X, ⟨e⟩⟩ := h
  have t := CategoryTheory.Limits.IsColimit.ofCorepresentableBy e
  exact ⟨_, _, rfl, ⟨t⟩⟩⟩

end GapRepresentingCones.Proofs
