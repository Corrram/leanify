import GapMatroidJC6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapMatroidJC6.Proofs
open GapMatroidJC6 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; simp_all [Set.subset_univ], by
  unfold claim0; intro X M hM A k l e; obtain ⟨rfl, rfl⟩ := e; rw [← Matroid.cRk_ground]; exact Matroid.cRk_mono M (by rw [hM]; exact Set.subset_univ _)⟩

theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro X M hM I hI K; exact ⟨fun _ => hI.subset_ground, fun hK e he => ⟨hI, (hK e).1 he.1, he.2⟩⟩, by
  unfold claim1; intro X M hM I hI K hK e he; exact hI.fundCircuit_isCircuit ((hK e).1 he.1) he.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X M hM K hK B hB; by_contra h; have hd : Disjoint B K := by rw [Set.disjoint_iff_inter_eq_empty, Set.inter_comm]; exact Set.not_nonempty_iff_eq_empty.1 h
  have hs : K ⊆ M.E \ B := Set.subset_sdiff.2 ⟨by rw [hM]; exact Set.subset_univ _, hd.symm⟩
  exact hK.dep.not_indep (hB.compl_isBase_dual.indep.subset hs)⟩

theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intros; exact ⟨rfl, rfl⟩, by
  unfold claim3; intro K _ L _ _; have h : FaithfulSMul K L := inferInstance; rw [dite_eq_left h]; exact inferInstance⟩

end GapMatroidJC6.Proofs
