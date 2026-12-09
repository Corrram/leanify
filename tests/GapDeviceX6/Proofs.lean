import GapDeviceX6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceX6.Proofs
open GapDeviceX6 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i J n hn h1; subst hn; rw [Ideal.span_eq] at h1; have h2 : Ideal.absNorm J = 1 := (by exact_mod_cast h1); rw [Ideal.absNorm_eq_one_iff.mp h2]; exact Submodule.mem_top⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨⟨ψ, rfl, h1⟩, ⟨φ, rfl, h2⟩⟩ := h; exact ⟨φ.comp ψ, rfl, @IsPRadical.trans _ _ _ _ _ _ ψ φ _ h1 h2⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; assumption⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; assumption⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; subst_vars; exact map_add _ _ _⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i hψ h; obtain ⟨φ, rfl⟩ := hψ; obtain ⟨a, ha⟩ := h; exact ⟨φ, rfl, AddChar.IsPrimitive.of_ne_one (fun e => ha (by simp [e]))⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i a h; obtain ⟨ψ, rfl, hq⟩ := h; rcases hq a with h | h | h <;> simp [h]⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i hχ ψ hψ a g hg h; obtain ⟨χ', rfl⟩ := hχ; obtain ⟨ψ', rfl⟩ := hψ; subst hg; obtain ⟨⟨ha0, ha1⟩, -⟩ := h 0; obtain rfl : ψ' = 1 := AddChar.ext _ _ (fun x => by simp [(h x).2]); simp only [XAt_coe]; exact @gaussSum_one_right _ _ _ (Fintype.ofFinite _) _ _ _ (fun e => by subst e; by_cases hu : IsUnit a; exacts [ha1 (MulChar.one_apply hu), ha0 (MulChar.map_nonunit _ hu)])⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i hχ ψ hψ a ha b hb; obtain ⟨χ', rfl⟩ := hχ; obtain ⟨ψ', rfl⟩ := hψ; subst ha hb; simp only [XAt_coe]; exact @jacobiSum_comm _ _ _ (Fintype.ofFinite _) _ _ _⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; subst_vars; rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i h; obtain ⟨ψ, rfl, hd, hu⟩ := h; exact @Valuation.IsUniformizer.val_lt_one _ _ _ _ ψ hd _ hu⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i h; obtain ⟨ψ, rfl, ⟨h⟩⟩ := h; exact ⟨ψ, rfl, ⟨h.toRankLeOne⟩⟩⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i a b r hr h; obtain ⟨⟨ψ, rfl, he⟩, hb⟩ := h; subst hr; exact he.sub_mod_lt a hb⟩
end GapDeviceX6.Proofs
