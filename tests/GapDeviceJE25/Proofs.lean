import GapDeviceJE25.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE25.Proofs
open GapDeviceJE25 Leanify.Types CategoryTheory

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

theorem je_img {X Y : LZSSetOf} (f : X ⟶ Y) (n : ℕ) (s : X.obj (Opposite.op (SimplexCategory.mk n))) :
    JESimplexImageOf ⟨X, n, s⟩ f = ⟨Y, n, f.app _ s⟩ := by
  
  have h : JESimplexImageOf ⟨X, n, s⟩ f = ⟨Y, n, (eqToHom rfl ≫ f).app _ s⟩ := dite_eq_left (c := (⟨X, n, s⟩ : JESimplexOf).1 = X) rfl
  exact h.trans (congrArg (fun g : X ⟶ Y => (⟨Y, n, g.app _ s⟩ : JESimplexOf)) (by rw [eqToHom_refl]; exact Category.id_comp f))
theorem je_face_deg (X : SSet.{0}) {N I : ℕ} (h : I ≤ N) (s : X.obj (Opposite.op (SimplexCategory.mk N))) :
    X.map (SimplexCategory.δ (Fin.ofNat (N + 2) I)).op (X.map (SimplexCategory.σ (Fin.ofNat (N + 1) I)).op s) = s := by
  have e : X.map (SimplexCategory.σ (Fin.ofNat (N + 1) I)).op ≫ X.map (SimplexCategory.δ (Fin.ofNat (N + 2) I)).op = 𝟙 _ :=
    SimplicialObject.δ_comp_σ_self' X (by ext; simp [Fin.ofNat, Nat.mod_eq_of_lt (show I < N + 1 by omega), Nat.mod_eq_of_lt (show I < N + 2 by omega)])
  exact congrArg (fun u => u s) e
theorem je_fin {N I J : ℕ} (h : I ≤ J) (hJ : J ≤ N) : Fin.ofNat (N + 1) I ≤ Fin.ofNat (N + 1) J := by
  rw [Fin.le_def]; simp only [Fin.ofNat]; rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
theorem je_deg {n d : ℕ} (s : (SSet.stdSimplex.{0}.obj (SimplexCategory.mk n)).obj (Opposite.op (SimplexCategory.mk d))) (a b : Fin (d + 1)) (h : a < b) (e : s a = s b) :
    s ∈ (SSet.stdSimplex.{0}.obj (SimplexCategory.mk n)).degenerate d := by
  rw [SSet.mem_degenerate_iff_notMem_nonDegenerate, SSet.stdSimplex.mem_nonDegenerate_iff_strictMono]
  exact fun k => absurd (k h) (by rw [e]; exact lt_irrefl _)
theorem je_const0 (j n : ℝ) : JEStdConstOf 0 j n = ⟨(SSet.stdSimplex.obj (SimplexCategory.mk ⌊n⌋₊) : LZSSetOf), 0, SSet.stdSimplex.const ⌊n⌋₊ (Fin.ofNat (⌊n⌋₊ + 1) ⌊j⌋₊) _⟩ := by
  unfold JEStdConstOf; rw [Nat.floor_zero]
theorem je_dim {x : JESimplexOf} {n : ℝ} (h : JESimplexOfDimOf x n) : JESimplexDimensionOf x = n := h
theorem je_dimdeg {x y : JESimplexOf} {i : ℝ} (h : y = JESimplexDegenOf x i) : JESimplexDimensionOf y = JESimplexDimensionOf x + 1 := by
  subst h; exact Nat.cast_succ _
theorem je_dimedge {x : JESimplexOf} {i j n : ℝ} (h : x = JEStdEdgeOf i j n) : JESimplexDimensionOf x = 1 := by
  subst h; exact Nat.cast_one
theorem je_dimtri {x : JESimplexOf} {i j k n : ℝ} (h : x = JEStdTriangleOf i j k n) : JESimplexDimensionOf x = 2 := by
  subst h; exact Nat.cast_ofNat
theorem je_n0 : Leanify.Prelude.isNat 0 := ⟨0, Nat.cast_zero⟩
theorem je_n1 : Leanify.Prelude.isNat 1 := ⟨1, Nat.cast_one⟩

/- simpimagedim -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; je_m, by
  unfold claim0; rintro X Y f ⟨X', n, s⟩ hx y hy e; obtain rfl : X' = X := hx; subst e; rw [je_img]; rfl⟩
/- simpimagedeg -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; je_m, by
  unfold claim1; rintro X Y f ⟨X', n, s⟩ hx y hy e; obtain rfl : X' = X := hx; subst e; rw [je_img]; exact fun h => SSet.degenerate_app_apply h f⟩
/- simpimagemono -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; je_m, by
  unfold claim2; rintro X Y f ⟨X', n, s⟩ hx y hy e; obtain rfl : X' = X := hx; subst e; rw [je_img]; exact fun ⟨h1, h2⟩ => by have := h1; exact (SSet.nonDegenerate_iff_of_mono f s).2 h2⟩
/- simpdegface -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro x hx y hy z s hs t ht h h1; have h := je_dim h; refine ⟨⟨je_nat hy, by rw [h]; exact h1⟩, fun e => ⟨je_nat hy, ?_, ?_⟩⟩ <;> rw [je_dimdeg e, h] <;> linarith [hx.2], by
  unfold claim3; rintro n hn i hi X ⟨X', m, s⟩ hx y hy hd h e; subst e
  have hm : (m : ℝ) = n := hd
  have h1 : ⌊i⌋₊ ≤ m := by have := Nat.floor_le_floor h; rwa [← hm, Nat.floor_natCast] at this
  unfold JESimplexFaceOf JESimplexDegenOf; exact congrArg (fun u => (⟨X', m, u⟩ : JESimplexOf)) (je_face_deg X' h1 s)⟩
/- simpdegdeg -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intro x hx y hy z s hs t ht h h1; have h := je_dim h; exact ⟨je_nat hy, by rw [h]; exact h1⟩, by
  unfold claim4; rintro n hn i hi X ⟨X', m, s⟩ hx y hy hd h e; subst e; exact SSet.σ_mem_degenerate _ _ _⟩
/- simpfacedim -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intro x hx y hy z s hs t ht h h1; have h := je_dim h; refine ⟨je_nat hy, ?_, ?_⟩ <;> rw [h] <;> linarith [hx.2], by
  unfold claim5; rintro n hn i hi X ⟨X', m, s⟩ hx y hy hd h e; subst e
  have hm : (m : ℝ) = n + 1 := hd
  rcases m with _ | m
  · have := hn.2; push_cast at hm; linarith
  · push_cast at hm; change (m : ℝ) = n; linarith⟩
/- simpjoined -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; intro x y hy z hz s hs h; have h := je_dim h; rw [h]; exact ⟨⟨je_n1, le_rfl, le_rfl⟩, fun _ => ⟨je_n0, le_rfl, zero_le_one⟩⟩, by
  unfold claim6; rintro X x hx y hy ⟨X', m, s⟩ he ⟨hd, rfl, rfl⟩
  obtain rfl : m = 1 := by exact_mod_cast (show (m : ℝ) = 1 from hd)
  simp only [JESimplexFaceOf, Nat.floor_one, Nat.floor_zero]
  exact ⟨X', _, _, rfl, rfl, ⟨⟨s, rfl, rfl⟩⟩⟩⟩
/- stdedgeface -/
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intro x y hy z hz s hs t ht a ha b hb h1 h2 h3; refine ⟨⟨⟨je_nat ha, h1, h2.trans h3⟩, je_nat hz, je_nat hy⟩, fun e => ⟨?_, ⟨je_nat ha, h2.trans h3⟩, je_nat hz, je_n0⟩⟩; rw [je_dimedge e]; exact ⟨je_n0, le_rfl, zero_le_one⟩, by
  unfold claim7; intro X i hi j hj k hk m hm n hn x hx h1 h2 h3; have f1 := Nat.floor_le_floor h1; have f2 := Nat.floor_le_floor h2; have f3 := Nat.floor_le_floor h3; rintro rfl; rw [je_const0]; unfold JEStdEdgeOf; rw [dite_eq_left (je_fin f1 (f2.trans f3))]
  simp only [JESimplexFaceOf, Nat.floor_zero]
  refine congrArg (fun u => (⟨_, 0, u⟩ : JESimplexOf)) (SSet.stdSimplex.ext _ _ fun t => ?_); fin_cases t; rfl⟩
/- stdedgeloop -/
theorem proof8 : obligation8 := ⟨by unfold meaningful8; intro x y hy z hz s hs t ht a ha b hb h1 h2 h3; exact ⟨⟨je_nat ha, h1, h2.trans h3⟩, je_nat hz, je_nat hy⟩, by
  unfold claim8; intro X i hi j hj k hk m hm n hn x hx h1 h2 h3; have f1 := Nat.floor_le_floor h1; have f2 := Nat.floor_le_floor h2; have f3 := Nat.floor_le_floor h3; rintro ⟨rfl, rfl⟩; unfold JEStdEdgeOf; rw [dite_eq_left le_rfl]; exact je_deg (d := 1) _ 0 1 (by decide) rfl⟩
/- stdtriface -/
theorem proof9 : obligation9 := ⟨by unfold meaningful9; intro x y hy z hz s hs t ht a ha b hb h1 h2 h3; refine ⟨⟨⟨je_nat ha, h1, h2, h3⟩, je_nat hs, je_nat hz, je_nat hy⟩, fun e => ⟨?_, ⟨je_nat ha, h1.trans h2, h3⟩, je_nat hs, je_nat hy⟩⟩; rw [je_dimtri e]; exact ⟨je_n1, one_le_two, one_le_two⟩, by
  unfold claim9; intro X i hi j hj k hk m hm n hn x hx h1 h2 h3; have f1 := Nat.floor_le_floor h1; have f2 := Nat.floor_le_floor h2; have f3 := Nat.floor_le_floor h3; rintro rfl; unfold JEStdEdgeOf JEStdTriangleOf; rw [dite_eq_left ⟨je_fin f1 (f2.trans f3), je_fin f2 f3⟩, dite_eq_left (je_fin (f1.trans f2) f3)]
  simp only [JESimplexFaceOf, Nat.floor_one]
  refine congrArg (fun u => (⟨_, 1, u⟩ : JESimplexOf)) (SSet.stdSimplex.ext _ _ fun t => ?_); fin_cases t <;> rfl⟩
/- stdconst -/
theorem proof10 : obligation10 := ⟨by unfold meaningful10; intro x y hy z hz s hs t ht a ha b hb h1 h2 h3; exact ⟨⟨je_nat ha, h1.trans (h2.trans h3)⟩, je_nat hy, je_nat_succ ht⟩, by
  unfold claim10; intro X i hi j hj k hk m hm n hn x hx h1 h2 h3; rintro rfl; unfold JEStdConstOf; rw [Nat.floor_add_one hm.2]; exact je_deg _ 0 1 (by simp) rfl⟩

end GapDeviceJE25.Proofs
