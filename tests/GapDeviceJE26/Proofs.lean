import GapDeviceJE26.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE26.Proofs
open GapDeviceJE26 Leanify.Types CategoryTheory

theorem je_nat {x : ℝ} (h : Leanify.Prelude.isInt x ∧ 0 ≤ x) : Leanify.Prelude.isNat x := by
  obtain ⟨⟨k, rfl⟩, h0⟩ := h
  exact ⟨k.toNat, by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast h0)⟩
theorem je_floor_succ {m n : ℝ} (h : n = m + 1) : ⌊m⌋ + 1 = ⌊n⌋ := by rw [h, Int.floor_add_one]
theorem je_int_add {x y : ℝ} (h : Leanify.Prelude.isInt x) (k : Leanify.Prelude.isInt y) : Leanify.Prelude.isInt (x + y) := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := k; exact ⟨a + b, by push_cast; ring⟩
theorem je_int_succ {x : ℝ} (h : Leanify.Prelude.isInt x) : Leanify.Prelude.isInt (x + 1) := je_int_add h ⟨1, by simp⟩
theorem je_int_pred {x : ℝ} (h : Leanify.Prelude.isInt x) : Leanify.Prelude.isInt (x - 1) := by
  obtain ⟨a, rfl⟩ := h; exact ⟨a - 1, by push_cast; ring⟩
theorem je_nat_succ {x : ℝ} (h : Leanify.Prelude.isInt x ∧ 0 ≤ x) : Leanify.Prelude.isNat (x + 1) :=
  je_nat ⟨je_int_succ h.1, by linarith [h.2]⟩
macro "je_m" : tactic => `(tactic| (
  intros
  repeat' first | refine And.intro ?_ ?_ | intro _
  all_goals first
    | assumption
    | exact je_nat (by assumption)
    | exact je_nat (And.left (by assumption))
    | exact And.left (by assumption)
    | exact And.right (by assumption)
    | exact je_int_succ (by assumption)
    | exact je_int_pred (by assumption)
    | exact je_int_add (by assumption) (by assumption)
    | exact je_nat_succ (by assumption)
    | exact ⟨0, Nat.cast_zero⟩
    | exact ⟨1, Nat.cast_one⟩
    | (simp_all; done)
    | linarith
    | infer_instance))

theorem je_horn {N : ℕ} (i j : Fin (N + 2)) (h : j ≠ i) : SSet.horn.face.{0} i j h ∈ SSet.nonDegenerate _ N := by
  rw [← SSet.nonDegenerate_iff_of_mono (SSet.Subcomplex.ι (SSet.horn.{0} (N + 1) i))]
  change SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j) ∈ _
  rw [SSet.stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono]; infer_instance
theorem je_horn1 (m : SimplexCategoryᵒᵖ) (a b : (SSet.horn.{0} 1 0 : SSet.{0}).obj m) : a = b := by
  induction m using Opposite.rec with | op m => induction m using SimplexCategory.rec with | _ d =>
  have k : ∀ c : (SSet.horn.{0} 1 0 : SSet.{0}).obj (Opposite.op (SimplexCategory.mk d)), ∀ t : Fin (d + 1), c.1 t = 0 := by
    rintro ⟨c, hc⟩ t
    obtain ⟨j, hj, hr⟩ := (SSet.mem_horn_iff_notMem_range c 0).1 hc
    have : c t ≠ j := fun e => hr ⟨t, e⟩
    change c t = 0; generalize c t = u at *; revert hj this; clear hr; fin_cases j <;> fin_cases u <;> simp
  exact Subtype.ext (SSet.stdSimplex.ext _ _ fun t => (k a t).trans (k b t).symm)
theorem je_horn2 (N I : ℕ) (hN : N = 1) (hI : I = 0) :
    ((SSet.horn.{0} N (Fin.ofNat (N + 1) I) : SSet.Subcomplex _) : LZSSetOf) = ((SSet.horn.{0} 1 0 : SSet.Subcomplex _) : LZSSetOf) := by
  subst hN hI; rfl

/- hornone -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; je_m, by
  unfold claim0; intro n hn X Y f g h; rw [je_horn2 _ _ Nat.floor_one Nat.floor_zero] at h; subst h; ext m y; exact je_horn1 m _ _⟩
/- ssopop -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; je_m, by
  unfold claim1; intro n hn X Y f g; rintro rfl; exact ⟨SSet.opFunctorCompOpFunctorIso.app X⟩⟩
/- stdop -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; je_m, by
  unfold claim2; intro n hn X Y f g; rintro rfl; exact ⟨SSet.stdSimplex.opIso _⟩⟩
/- hornface -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; je_m, by
  unfold claim3; intro X i hi j hj n hn x hx h1 h2 h3 e; subst e
  have f1 := Nat.floor_le_floor h1; have f2 := Nat.floor_le_floor h2; have h4 : ⌊j⌋₊ ≠ ⌊i⌋₊ := fun u => h3 (by obtain ⟨a, rfl⟩ := je_nat hi; obtain ⟨b, rfl⟩ := je_nat hj; simpa using u)
  unfold JEHornFaceOf; rw [Nat.floor_add_one hn.2] at *
  have h5 : Fin.ofNat (⌊n⌋₊ + 1 + 1) ⌊j⌋₊ ≠ Fin.ofNat (⌊n⌋₊ + 1 + 1) ⌊i⌋₊ := by rw [ne_eq, Fin.ext_iff]; simp only [Fin.ofNat]; rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine Eq.mpr (congrArg JESimplexNondegenerateOf (dite_eq_left h5)) ?_; exact je_horn _ _ h5⟩
/- walkto -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X x hx y hy rfl rfl; exact ⟨_, _, _, rfl, rfl, ⟨SSet.coherentIso.hom⟩⟩⟩
/- walkback -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro X x hx y hy rfl rfl; exact ⟨_, _, _, rfl, rfl, ⟨SSet.coherentIso.inv⟩⟩⟩
/- walkne -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro X x hx y hy rfl rfl h
  have h1 : SSet.coherentIso.x₀.{0} = SSet.coherentIso.x₁ := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  have h2 : (WalkingIso.zero.{0}) = WalkingIso.one := congrArg (fun u : ComposableArrows WalkingIso 0 => u.obj 0) h1
  exact absurd (congrArg WalkingIso.equivBool h2) (by decide)⟩

end GapDeviceJE26.Proofs
