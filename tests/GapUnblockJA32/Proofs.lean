import GapUnblockJA32.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA32.Proofs
open GapUnblockJA32 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro R _ S _ T _ P f g ⟨h, ⟨φ, rfl, hφ⟩, ψ, rfl, hψ⟩; exact ⟨ψ.comp φ, rfl, h φ ψ hφ hψ⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro R _ S _ T _ P f e ⟨⟨E, rfl⟩, hb⟩ ⟨h, φ, rfl, hφ⟩; exact ⟨E.comp φ, rfl, h.1 φ (RingEquiv.ofBijective E hb) hφ⟩⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro R _ T _ P e ⟨⟨E, rfl⟩, hb⟩ ⟨h, hi⟩
  have h1 := h.1 (RingHom.id R) (RingEquiv.ofBijective E hb) (hi R)
  have e : ((RingEquiv.ofBijective E hb : R ≃+* T) : R →+* T).comp (RingHom.id R) = E := RingHom.ext fun _ => rfl
  change P.mem (((RingEquiv.ofBijective E hb : R ≃+* T) : R →+* T).comp (RingHom.id R)) at h1; rw [e] at h1; exact ⟨E, rfl, h1⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro R _ S _ Q P f rfl ⟨h, φ, rfl, hφ⟩; exact ⟨φ, rfl, RingHom.locally_of h φ hφ⟩⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro R _ S _ Q P f rfl h ⟨φ, rfl, s, hs, hφ⟩
  exact ⟨φ, rfl, h φ s hs fun r => hφ r.1 r.2⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro R _ S _ P f ⟨F, rfl⟩ rfl hs; exact ⟨F, rfl, RingHom.Finite.of_surjective F hs⟩⟩

end GapUnblockJA32.Proofs
