import GapRulesJC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapRulesJC2.Proofs
open GapRulesJC2 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; assumption, by
  unfold claim0; rintro f c k ⟨i, rfl⟩ m _ n _ ⟨rfl, a, b, rfl, hb, h⟩; have := Nat.Partrec.Code.evaln_bound (Part.mem_ofOption.1 h); rw [Nat.floor_natCast] at this; exact_mod_cast this⟩

theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro x y z s hs t ht a _ b _; exact ⟨hs, fun _ => ht.1⟩, by
  unfold claim1; rintro f g c k _ l ⟨_, hl⟩ m _ n _ rfl rfl ⟨a, b, ha, hb, h⟩; exact ⟨a, b, ha, hb, Part.mem_ofOption.2 (Nat.Partrec.Code.evaln_mono (Nat.floor_le_floor hl) (Part.mem_ofOption.1 h))⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro c l _ m _ n _ ⟨⟨a, b, ha, hb, h⟩, ⟨a', b', ha', hb', h'⟩⟩; have e : a = a' := by (exact_mod_cast ha.trans ha'.symm)
  subst e; rw [← hb, ← hb', Part.mem_unique h h']⟩

theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intros; assumption, by
  unfold claim3; rintro c _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ rfl; refine ⟨j, i, rfl, rfl, ?_⟩; rw [Nat.floor_natCast, Nat.Partrec.Code.eval_const]; exact Part.mem_some i⟩

theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intros; assumption, by
  unfold claim4; rintro c n _ rfl; rw [Nat.floor_natCast, ← Nat.Partrec.Code.encodeCode_eq, ← Nat.Partrec.Code.ofNatCode_eq]; exact (Denumerable.ofNat_encode c).symm⟩

theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intros; exact ⟨by assumption, by assumption⟩, by
  unfold claim5; rintro c _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h; have := (Nat.Partrec.Code.curry_inj h).2; simpa using this⟩

end GapRulesJC2.Proofs
