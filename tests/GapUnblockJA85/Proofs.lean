import GapUnblockJA85.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA85.Proofs
open GapUnblockJA85 Leanify.Types

theorem ofWeight {K L M : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M] [Module.Finite K M]
    {r : L → M → M} {a b : L → K} (ha : ∃ x, ¬a x = 0)
    (hb : ∃ (_ : LieRing.IsNilpotent L) (h : JAIsLieRep K r), JARepWeightSpace h b ≠ ⊥) : JALieString r a b := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨n, h, hw⟩ := hb
  exact ⟨n, inferInstance, inferInstance, inferInstance, inferInstance, h, fun e => hx (by rw [e]; rfl), hw⟩
section
variable {K L M : Type} [CommRing K] [LieRing L] [LieAlgebra K L] [n : LieRing.IsNilpotent L] [AddCommGroup M] [Module K M]
theorem spaceBot {r : L → M → M} (h : JAIsLieRep K r) (a : L → K) : letI := h.choose; haveI := h.choose_spec.1
    JARepWeightSpace h a = ⊥ ↔ LieModule.genWeightSpace M a = ⊥ := by
  let := h.choose; have := h.choose_spec.1
  exact LieSubmodule.toSubmodule_eq_bot (LieModule.genWeightSpace M a : LieSubmodule K L M)
theorem topNe {r : L → M → M} {a b : L → K} (h : JALieString r a b) {k : ℕ} (hk : k ≤ JARepString h true) :
    JARepWeightSpace h.rep (k • a + b) ≠ ⊥ := by
  let := h.rep.choose; have := h.rep.choose_spec.1
  have := h.tors; have := h.dom; have := h.mtors; have := h.noeth
  rw [Ne, spaceBot]
  exact LieModule.genWeightSpace_nsmul_add_ne_bot_of_le a ⟨b, fun e => h.weight ((spaceBot h.rep b).2 e)⟩ hk
theorem topBot {r : L → M → M} {a b : L → K} (h : JALieString r a b) :
    JARepWeightSpace h.rep ((JARepString h true + 1) • a + b) = ⊥ := by
  let := h.rep.choose; have := h.rep.choose_spec.1
  have := h.tors; have := h.dom; have := h.mtors; have := h.noeth
  rw [spaceBot]
  exact LieModule.genWeightSpace_chainTopCoeff_add_one_nsmul_add a ⟨b, fun e => h.weight ((spaceBot h.rep b).2 e)⟩ h.ne
end

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro K _ _ L _ _ _ M _ _ _ r α β m hr _; exact ⟨⟨‹_›, hr⟩, fun _ => ⟨‹_›, hr⟩⟩, by
  unfold claim0; intro K _ _ L _ _ _ M _ _ _ r α β m hr ⟨x, hx⟩ ⟨h1, h2⟩
  have hn : ∃ (_ : LieRing.IsNilpotent L), JAIsLieRep K r := ⟨‹_›, hr⟩
  rw [dite_eq_left hn] at h1 h2
  let := hn.choose_spec.choose; have := hn.choose_spec.choose_spec.1
  have := LieModule.disjoint_genWeightSpace K L M (fun e => hx (congrFun e x) : α ≠ β)
  have h3 : m ∈ LieModule.genWeightSpace M α ⊓ LieModule.genWeightSpace M β := ⟨h1, h2⟩
  rw [this.eq_bot] at h3; exact h3⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro K _ _ L _ _ _ M _ _ _ s t a b _ ht ha; exact ofWeight ht ha, by
  unfold claim1; intro K _ _ L _ _ _ M _ _ _ r α β γ hr ha hb hg
  have hs := ofWeight ha hb
  rw [hg, dite_eq_left hs]; exact ⟨‹_›, hs.rep, topNe hs le_rfl⟩⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro K _ _ L _ _ _ M _ _ _ s t a b p _ ht ha; exact ofWeight ht ha, by
  unfold claim2; intro K _ _ L _ _ _ M _ _ _ r α β γ δ hr ha hb hg hd ⟨_, h, hw⟩
  have hs := ofWeight ha hb
  refine hw ?_
  have e : δ = (JARepString hs true + 1) • α + β := funext fun x => by
    rw [hd, hg, dite_eq_left hs]; simp only [Pi.add_apply, Pi.smul_apply, add_smul, one_smul]; ring
  rw [e]; exact topBot hs⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro K _ _ L _ _ _ M _ _ _ s t a b _ ht ha; exact ⟨ofWeight ht ha, fun _ => ofWeight ht ha⟩, by
  unfold claim3; intro K _ _ L _ _ _ M _ _ _ r α β γ hr ha hb hg h1 x
  have hs := ofWeight ha hb
  rw [dite_eq_left hs] at h1 hg
  rw [hg, Nat.cast_eq_one.1 h1, one_smul]; rfl⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro K _ _ L _ _ _ M _ _ _ s t a b _ ht ha _; exact ofWeight ht ha, by
  unfold claim4; intro K _ _ L _ _ _ M _ _ _ r α β γ hr ha hb hc hg
  have hs := ofWeight ha hb
  by_contra! h0
  have e : (JARepString hs true + 1) • α + β = α := by
    rw [dite_eq_left hs] at hg
    rw [add_smul, one_smul, add_right_comm, ← hg, show γ = 0 from funext h0, zero_add]
  have := topBot hs; rw [e] at this; obtain ⟨_, h, hw⟩ := hc; exact hw this⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intro K _ _ L _ _ _ M _ _ _ s t a b _ ht ha _ _; exact ofWeight ht ha, by
  unfold claim5; intro K _ _ L _ _ _ M _ _ _ r α β δ hr ha hb hd h0
  have hs := ofWeight ha hb
  rw [dite_eq_left hs]
  by_contra h1
  refine h0 ⟨‹_›, hs.rep, ?_⟩
  have e : δ = 1 • α + β := funext fun x => by rw [hd, one_smul, add_comm]; rfl
  rw [e]; exact topNe hs (Nat.one_le_iff_ne_zero.2 fun e => h1 (by rw [e, Nat.cast_zero]))⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intro K _ _ L _ _ _ M _ _ _ s t a b _ ht ha hb; exact ⟨ofWeight ht ha, ofWeight (ht.imp fun p hp => by rw [hb]; exact neg_ne_zero.2 hp) ha⟩, by
  unfold claim6; intro K _ _ L _ _ _ M _ _ _ r α β δ hr ha hb hd
  have hs := ofWeight ha hb
  have ha' : ∃ x, ¬δ x = 0 := ha.imp fun p hp => by rw [hd]; exact neg_ne_zero.2 hp
  have e : δ = -α := funext hd
  subst e
  rw [dite_eq_left hs, dite_eq_left (ofWeight ha' hb)]; rfl⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro K _ _ L _ _ _ M _ _ _ r α x y hr ⟨_, h, hw⟩
  let := h.choose; have := h.choose_spec.1
  exact LieModule.LinearWeights.map_add (R := K) (M := M) α (fun e => hw ((spaceBot h α).2 e)) x y⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro K _ _ L _ _ _ M _ _ _ r α hr h0 ⟨_, h, hw⟩ x
  let := h.choose; have := h.choose_spec.1
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  obtain ⟨k, hk⟩ := (LieModule.mem_genWeightSpace M α m).1 hm x
  have e : LieModule.toEnd K L M x = 0 := LinearMap.ext fun m => (h.choose_spec.2 x m).trans (h0 x m)
  have e2 : (0 - α x • (1 : Module.End K M)) ^ k = ((-α x) ^ k) • 1 := by rw [zero_sub, ← neg_smul, smul_pow, one_pow]
  rw [e, e2, LinearMap.smul_apply, Module.End.one_apply, smul_eq_zero] at hk
  exact neg_eq_zero.1 (eq_zero_of_pow_eq_zero (hk.resolve_right hm0))⟩

end GapUnblockJA85.Proofs
