import GapUnblockJA86.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA86.Proofs
open GapUnblockJA86 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro K _ G _ _ _ V _ _ _ _ r h; obtain ⟨⟨φ, rfl⟩, _⟩ := h; exact ⟨φ, fun _ _ => rfl⟩, by
  unfold claim0; intro K _ G _ _ _ V _ _ _ _ r h
  obtain ⟨⟨φ, hφ⟩, hc⟩ := h
  have hr : QAIsRep K r := ⟨φ, fun g v => congrFun (congrFun hφ g) v⟩
  have e : (↑(Representation.invariants (QArep K r)) : Set V) = ⋂ g, {v | r g v = v} := by
    ext v; simp [Representation.mem_invariants, QArep_apply K hr]
  rw [e]; exact isClosed_iInter fun g => isClosed_eq (hc g) continuous_id⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; assumption, by
  unfold claim1; intro K _ G _ _ _ V _ _ _ _ r f hf g h; exact (h.2 g).comp (hf.comp (continuous_const.mul continuous_id))⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; assumption, by
  unfold claim2; intro K _ G _ _ _ V _ _ _ _ r f g h u w hr hu
  obtain ⟨⟨φ, rfl⟩, _⟩ := hr
  funext x; rw [(hu x).2, (hu x).1]; simp [map_mul, mul_assoc]⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intros; assumption, by
  unfold claim3; intro K _ G _ _ _ V _ _ _ _ r v f hf g hr
  obtain ⟨⟨φ, rfl⟩, _⟩ := hr
  funext x; simp only [hf]; rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro K _ G _ H _ V _ _ _ r f hf s ⟨⟨φ, hφ⟩, hc⟩ hs
  have e : ∀ h, s h = r (f h) := fun h => funext (hs h)
  refine ⟨?_, fun h => by rw [e]; exact hc _⟩
  obtain ⟨ψ, rfl⟩ : ∃ ψ : H →* G, ⇑ψ = f := hf
  exact ⟨φ.comp ψ, funext fun h => by rw [e, ← hφ]; rfl⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro K _ L _ _ _ _ D hD h
  obtain ⟨x, hx⟩ := LieDerivation.IsKilling.exists_eq_ad (R := K) (L := L)
    { toLinearMap := hD.mk' D, leibniz' := fun a b => by
        change D ⁅a, b⁆ = ⁅a, D b⁆ - ⁅b, D a⁆
        rw [h, ← lie_skew b (D a), sub_neg_eq_add, add_comm] }
  refine ⟨x, fun y => ?_⟩
  have := DFunLike.congr_fun hx y
  rw [LieDerivation.ad_apply_apply] at this; exact this.symm⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro K _ L _ _ _ _ D E F h ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  exact ⟨⁅x, y⁆, fun z => by rw [h, hx, hy, hy, hx, lie_lie]⟩⟩

end GapUnblockJA86.Proofs
