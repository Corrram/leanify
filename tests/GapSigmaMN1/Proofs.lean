import GapSigmaMN1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSigmaMN1.Proofs
open GapSigmaMN1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro I X A z j hj
  subst hj
  exact z.2.2⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro I X A y z a ha b hb j hj k hk h
  obtain ⟨hab, hjk⟩ := h
  subst ha hb hj hk
  obtain ⟨i, x, hx⟩ := y
  obtain ⟨i', x', hx'⟩ := z
  change i = i' at hjk
  subst hjk
  change x = x' at hab
  subst hab
  rfl⟩

theorem proof2 : obligation2 := ⟨by
  unfold meaningful2
  intro I X A i x hx b
  refine ⟨⟨i, x, hx⟩, ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨j, y, hy⟩ ⟨h1, h2⟩
  change j = i at h1
  change y = x at h2
  subst h1
  subst h2
  rfl, by
  unfold claim2
  intro I X A i x hx z hz
  rw [hz]
  have h := Classical.epsilon_spec (p := fun v : (Σ j, ↥(A j)) =>
    ((famEquivOf I (Σ j, ↥(A j))) v).fst = i ∧ MNSigmaValOf.val I v = x) ⟨⟨i, x, hx⟩, rfl, rfl⟩
  exact h.2⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3
  intro I X A i x hx b
  refine ⟨⟨i, x, hx⟩, ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨j, y, hy⟩ ⟨h1, h2⟩
  change j = i at h1
  change y = x at h2
  subst h1
  subst h2
  rfl, by
  unfold claim3
  intro I X A i x hx z hz
  rw [hz]
  have h := Classical.epsilon_spec (p := fun v : (Σ j, ↥(A j)) =>
    ((famEquivOf I (Σ j, ↥(A j))) v).fst = i ∧ MNSigmaValOf.val I v = x) ⟨⟨i, x, hx⟩, rfl, rfl⟩
  exact h.1⟩

theorem proof4 : obligation4 := ⟨by
  unfold meaningful4
  intro I X A i x hx z hd
  refine ⟨⟨i, x, hx⟩, rfl, ?_⟩
  rintro ⟨j, y, hy⟩ h
  change y = x at h
  subst h
  by_cases hji : j = i
  · subst hji; rfl
  · exact absurd hy (hd j hji), by
  unfold claim4
  intro I X A i x hx z hd hz
  have h := Classical.epsilon_spec (p := fun v : (Σ j, ↥(A j)) => MNSigmaValOf.val I v = x) ⟨⟨i, x, hx⟩, rfl⟩
  rw [← hz] at h
  obtain ⟨j, y, hy⟩ := z
  change y = x at h
  subst h
  by_contra hne
  exact hd j hne hy⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X Y f A z x hx y hy hA
  subst hx hy
  obtain ⟨i, w, hw⟩ := z
  have h := (hA i w).1 hw
  exact h⟩

end GapSigmaMN1.Proofs
