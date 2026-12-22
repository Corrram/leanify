import GapBaseJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapBaseJC1.Proofs
open GapBaseJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X Y N _ f hf A M hM I hI J hJ h; subst h; have e : J = f '' I := Set.ext hJ; subst e; exact ⟨fun h => (Matroid.comapOn_indep_iff.1 h).1, fun h => Matroid.comapOn_indep_iff.2 ⟨h, hf.injOn, hI⟩⟩⟩

theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro X A B hAB M hM N hN; have e : A ∩ B = ∅ := hAB.trans (by ext z; exact ⟨fun h => h trivial, fun h => h.elim⟩); have hd : Disjoint M.E N.E := hM ▸ hN ▸ Set.disjoint_iff_inter_eq_empty.2 e; exact ⟨hd, hd.symm⟩, by
  unfold claim1; intro X A B hAB M hM N hN; have e : A ∩ B = ∅ := hAB.trans (by ext z; exact ⟨fun h => h trivial, fun h => h.elim⟩); have hd : Disjoint M.E N.E := hM ▸ hN ▸ Set.disjoint_iff_inter_eq_empty.2 e; rw [dite_eq_left hd, dite_eq_left hd.symm]; exact Matroid.disjointSum_comm⟩

theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro X A B hAB M hM N hN I hI D hD; have e : A ∩ B = ∅ := hAB.trans (by ext z; exact ⟨fun h => h trivial, fun h => h.elim⟩); have hd : Disjoint M.E N.E := hM ▸ hN ▸ Set.disjoint_iff_inter_eq_empty.2 e; exact hd, by
  unfold claim2; intro X A B hAB M hM N hN I hI D hD h; have e : A ∩ B = ∅ := hAB.trans (by ext z; exact ⟨fun h => h trivial, fun h => h.elim⟩); have hd : Disjoint M.E N.E := hM ▸ hN ▸ Set.disjoint_iff_inter_eq_empty.2 e; rw [dite_eq_left hd] at h; subst h; rw [Matroid.disjointSum_indep_iff]; have h1 : I ∩ M.E = I := Set.inter_eq_left.2 (by rw [hM]; exact hI); have h2 : I ∩ N.E = ∅ := by { rw [hN]; exact Set.eq_empty_of_subset_empty fun z hz => e ▸ ⟨hI z hz.1, hz.2⟩ }; rw [h1, h2]; exact ⟨fun h => h.1, fun h => ⟨h, N.empty_indep, fun z hz => Or.inl (hM ▸ hI z hz)⟩⟩⟩

theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro X M _ B hB e he; exact ⟨hB, he⟩, by
  unfold claim3; intro X M _ B hB e he; exact Matroid.fundCocircuit_isCocircuit he hB⟩

theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro X M hM 𝓑 h; subst h; exact ⟨M.exists_isBase, M.isBase_exchange, fun Y hY => (funext fun I => propext (M.indep_iff' (I := I)) : M.Indep = fun x => ∃ B ∈ {B | M.IsBase B}, x ⊆ B) ▸ M.maximality Y (hM ▸ hY), fun B _ => Set.subset_univ B⟩, by
  unfold claim4; intro X M hM 𝓑 h; subst h; split; { exact Matroid.ext_isBase hM.symm fun B _ => Iff.rfl }; { rename_i h; exact (h ⟨M.exists_isBase, M.isBase_exchange, fun Y hY => (funext fun I => propext (M.indep_iff' (I := I)) : M.Indep = fun x => ∃ B ∈ {B | M.IsBase B}, x ⊆ B) ▸ M.maximality Y (hM ▸ hY), fun B _ => Set.subset_univ B⟩).elim }⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro t; exact DyckWord.toTree_ofTree t⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro w; exact congrArg Nat.cast (DyckWord.numNodes_toTree w)⟩

theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; intro x y z hz s hs t; refine ⟨fun _ => hz, fun ht a => ⟨fun _ => hs, fun ha _ => ⟨?_, ?_⟩⟩⟩; { exact (Finset.finite_toSet (BinaryTree.treesOfNumNodesEq ⌊s⌋₊)).subset fun b hb => (ha b).1 hb }; exact (Finset.finite_toSet (BinaryTree.treesOfNumNodesEq ⌊z⌋₊)).subset fun b hb => (ht b).1 hb, by
  unfold claim7; intro x t m hm n hn a ha b hb ht hx; have h1 : a.Finite := (Finset.finite_toSet (BinaryTree.treesOfNumNodesEq ⌊m⌋₊)).subset fun p hp => (ha p).1 hp; have h2 : b.Finite := (Finset.finite_toSet (BinaryTree.treesOfNumNodesEq ⌊n⌋₊)).subset fun p hp => (hb p).1 hp; rw [dite_eq_left ⟨h1, h2⟩] at hx; subst hx; obtain ⟨k, rfl⟩ := hm; obtain ⟨l, rfl⟩ := hn; simp only [Nat.floor_natCast, BinaryTree.mem_treesOfNumNodesEq] at ha hb; obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ht); obtain ⟨hp, hq⟩ := Finset.mem_product.1 hpq; have e1 := (ha p).1 (h1.mem_toFinset.1 hp); have e2 := (hb q).1 (h2.mem_toFinset.1 hq); subst e1; subst e2; change ((BinaryTree.numNodes p + BinaryTree.numNodes q + 1 : ℕ) : ℝ) = _; push_cast; rfl⟩

theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; intro μ w _ h; exact ⟨_, μ.rowLens_sorted, h⟩, by
  unfold claim8; intro μ w _ h; subst h; split; { rename_i h; have e : h.choose = μ.rowLens := (List.map_injective_iff.2 Nat.cast_injective h.choose_spec.2).symm; have key : ∀ v (hv : v.SortedGE), v = μ.rowLens → YoungDiagram.ofRowLens v hv = μ := by { rintro v hv rfl; exact YoungDiagram.ofRowLens_to_rowLens_eq_self }; exact key _ _ e }; { rename_i h; exact (h ⟨_, μ.rowLens_sorted, rfl⟩).elim }⟩

end GapBaseJC1.Proofs
