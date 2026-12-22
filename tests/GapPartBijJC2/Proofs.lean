import GapPartBijJC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapPartBijJC2.Proofs
open GapPartBijJC2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X A C x y z ⟨P, rfl⟩ ⟨⟨s, Q, hQ, h1⟩, ⟨s', Q', hQ', h2⟩⟩; obtain ⟨t, ht, hx, hy⟩ := h1; obtain ⟨t', ht', hy', hz⟩ := h2; have e : t = t' := P.eq_of_mem_of_mem (by have := SetLike.mem_coe.2 ht; rw [hQ] at this; exact this) (by have := SetLike.mem_coe.2 ht'; rw [hQ'] at this; exact this) hy hy'; subst e; exact ⟨A, P, rfl, t, (by have := SetLike.mem_coe.2 ht; rw [hQ] at this; exact this), hx, hz⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X A C x y ⟨P, rfl⟩ ⟨hx, rfl⟩; exact ⟨A, P, rfl, P.rel_rfl_iff.2 hx⟩⟩

theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; rintro X A C x B ⟨P, rfl⟩ hx; exact ⟨Set.mem_sUnion.2 (P.mem_iff_exists.1 hx), A, P, rfl⟩, by
  unfold claim2; rintro X A C x B ⟨P, rfl⟩ hx rfl
  have e : {w | ∃ (s : Set X) (Q : Partition s), (Q : Set (Set X)) = ↑P ∧ Q.Rel w x} = P.partOf x := by
    ext w
    constructor
    · rintro ⟨s, Q, hQ, t, ht, h1, h2⟩; exact ⟨t, (by have := SetLike.mem_coe.2 ht; rw [hQ] at this; exact this), h2, h1⟩
    · intro h; exact ⟨A, P, rfl, Partition.rel_comm.1 h⟩
  have h := P.partOf_mem hx; rw [← e] at h; exact SetLike.mem_coe.2 h⟩

theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; rintro X A C x y B ⟨P, rfl⟩ hx _; exact ⟨Set.mem_sUnion.2 (P.mem_iff_exists.1 hx), A, P, rfl⟩, by
  unfold claim3; rintro X A C x y B ⟨P, rfl⟩ hx ⟨hy, rfl⟩; obtain ⟨s, Q, hQ, h⟩ := hy; exact ⟨s, Q, hQ, h⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X A C r x hx y hy ⟨P, rfl⟩ ⟨s, Q, hQ, hr⟩ ⟨s', Q', hQ', t, ht, h1, h2⟩; have ht2 : t ∈ Q := by (have := SetLike.mem_coe.2 ht; rw [hQ', ← hQ] at this; exact this)
  have h : Q.Rel x y := ⟨t, ht2, h1, h2⟩
  exact (hr.apply_eq_apply_iff_rel h.left_mem).2 h⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro X A C r x ⟨_, s, Q, _, hr⟩; exact hr.idem⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro X A C ⟨P, rfl⟩; exact Set.sdiff_singleton_eq_self P.empty_notMem⟩

theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; intro X Y I _ f A hne g i x hx hd hc; exact ⟨fun i j hij => Set.disjoint_left.2 fun p hp hq => ((congrFun (hd i j hij) p).mp ⟨hp, hq⟩ : ¬True) trivial, hne, hc⟩, by
  unfold claim7; intro X Y I _ f A hne g i x hx hd hc e; have H : Pairwise (Function.onFun Disjoint A) ∧ (∀ i, (A i).Nonempty) ∧ ∀ x, ∃ i, x ∈ A i := ⟨fun i j hij => Set.disjoint_left.2 fun p hp hq => ((congrFun (hd i j hij) p).mp ⟨hp, hq⟩ : ¬True) trivial, hne, hc⟩
  rw [dite_eq_left H] at e; rw [e]; show f ((IndexedPartition.mk' A H.1 H.2.1 H.2.2).index x) x = f i x; rw [(IndexedPartition.mk' A H.1 H.2.1 H.2.2).mem_iff_index_eq.1 hx]⟩

end GapPartBijJC2.Proofs
