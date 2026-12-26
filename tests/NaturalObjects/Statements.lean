import NaturalObjects.Article
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Claims of `article.tex` and statements written by hand

What the claims say, in Mathlib's words: a vector of `ℝ²` is one of `EuclideanSpace ℝ (Fin 2)`, a
sequence is a function on `ℕ`, and `x ∈ [0,1]` is `x ∈ Set.Icc 0 1`. The claims about numbers,
functions and sets of numbers are these statements by definition (`Iff.rfl`). -/

namespace NaturalObjects.Statements
open Leanify

/-! ## Vectors and matrices -/

/-- A vector of the vocabulary with the dimension `n` is one of `ℝⁿ`. -/
theorem forall_vec (n : ℕ) (p : Vectors.Vec → Prop) :
    (∀ x : Vectors.Vec, Vectors.dim x = n → p x) ↔ ∀ v : Fin n → ℝ, p ⟨n, v⟩ := by
  refine ⟨fun h v => h _ rfl, fun h x hx => ?_⟩
  obtain ⟨m, v⟩ := x
  obtain rfl : m = n := Nat.cast_injective (R := ℝ) hx
  exact h v

theorem at_mk {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : Vectors.at' ⟨n, v⟩ i = v i := by simp [Vectors.at']

theorem zero_mk (n : ℕ) (v : Fin n → ℝ) : Vectors.zero (Vectors.dim ⟨n, v⟩) = ⟨n, 0⟩ := by
  show Vectors.mk ⌊((n : ℕ) : ℝ)⌋₊ (fun _ => 0) = _
  rw [Nat.floor_natCast]; rfl

theorem mk_eq {n : ℕ} {v w : Fin n → ℝ} : ((⟨n, v⟩ : Vectors.Vec) = ⟨n, w⟩) ↔ v = w :=
  ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => h ▸ rfl⟩

theorem norm_mk (n : ℕ) (v : Fin n → ℝ) : Vectors.norm ⟨n, v⟩ = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ := by
  show Real.sqrt (∑ i ∈ Finset.range n, Vectors.at' ⟨n, v⟩ i * Vectors.at' ⟨n, v⟩ i) = _
  rw [EuclideanSpace.norm_eq, Finset.sum_range]
  simp only [at_mk, Real.norm_eq_abs, sq, abs_mul_abs_self]

theorem add_mk (n : ℕ) (v w : Fin n → ℝ) : Vectors.add ⟨n, v⟩ ⟨n, w⟩ = ⟨n, v + w⟩ :=
  mk_eq.2 (funext fun i => by simp [at_mk])

/-- `Let $x\in\mathbb{R}^2$. If $x\ne0$, then $\lVert x\rVert>0$.` -/
example : claim0 ↔ ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → 0 < ‖x‖ := by
  refine (forall_vec 2 _).trans ?_
  simp only [zero_mk, mk_eq, norm_mk]
  exact ⟨fun h x hx => h x.ofLp fun h' => hx (WithLp.ofLp_injective 2 h'), fun h v hv => h _ fun h' => hv (congrArg WithLp.ofLp h')⟩

/-- `For all $x\in\mathbb{R}^2$ and $y\in\mathbb{R}^2$ we have $\lVert x+y\rVert\le\lVert x\rVert+\lVert y\rVert$.` -/
example : claim2 ↔ ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
  refine (forall_vec 2 _).trans ((forall_congr' fun v => forall_vec 2 _).trans ?_)
  simp only [add_mk, norm_mk]
  exact ⟨fun h x y => h x.ofLp y.ofLp, fun h v w => h _ _⟩

theorem det_mk {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrices.det ⟨n, n, A⟩ = A.det :=
  congrArg Matrix.det (Matrix.ext fun i j => by simp [Matrices.sq, Matrices.at'])

theorem mat_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ((⟨m, n, A⟩ : Matrices.Mat) = Matrices.zero (Matrices.rows ⟨m, n, A⟩) (Matrices.cols ⟨m, n, A⟩)) ↔ A = 0 := by
  rw [show Matrices.zero (Matrices.rows ⟨m, n, A⟩) (Matrices.cols ⟨m, n, A⟩) = ⟨⌊(m : ℝ)⌋₊, ⌊(n : ℝ)⌋₊, 0⟩ from rfl,
    Nat.floor_natCast, Nat.floor_natCast]
  exact ⟨fun h => eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2, fun h => h ▸ rfl⟩

/-- `Every $n\times n$ matrix $A$ with $\det A=1$ satisfies $A\ne0$.` -/
example : claim4 ↔ ∀ n : ℕ, 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ, A.det = 1 → A ≠ 0 := by
  constructor
  · intro h n hn A hA h0
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact h n ⟨n, n, A⟩ ⟨⟨h1, h1⟩, ⟨rfl, rfl⟩, (det_mk A).trans hA⟩ ((mat_eq_zero A).2 h0)
  · rintro h _ ⟨m, n, A⟩ ⟨⟨hm, -⟩, ⟨rfl, hn⟩, hd⟩ h0
    obtain rfl : n = m := Nat.cast_injective (R := ℝ) hn
    exact h n (Nat.one_le_cast.1 hm) A ((det_mk A).symm.trans hd) ((mat_eq_zero A).1 h0)

/-! ## Terms of a sequence -/

/-- `Let $(a_n)_{n\ge1}$ be a sequence of real numbers with $a_n>0$. Then $a_3>0$.` -/
example : claim5 ↔ ∀ a : ℕ → ℝ, (∀ n ≥ 1, 0 < a n) → 0 < a 3 := by
  classical
  refine ⟨fun h a ha => ?_, fun h x hx => ?_⟩
  · let x : ℝ → ℝ := fun r => if Prelude.isInt r ∧ 0 ≤ r then a ⌊r⌋₊ else 0
    have hx : ∀ n : ℕ, x n = a n := fun n => by
      rw [show x n = a ⌊(n : ℝ)⌋₊ from ite_eq_left ⟨⟨n, by simp⟩, n.cast_nonneg⟩, Nat.floor_natCast]
    have h3 : 0 < x (3 : ℕ) := by
      refine h x ⟨fun r hr => ite_eq_right hr, ?_⟩
      rintro _ ⟨⟨n, rfl⟩, h1⟩
      rw [hx]; exact ha n (by exact_mod_cast h1)
    rwa [hx] at h3
  · exact h (fun n => x n) fun n hn => hx.2 n ⟨⟨n, rfl⟩, by exact_mod_cast hn⟩

/-! ## Conditions at the end -/

example : claim8 ↔ ∀ a b : ℝ, 1 < a ∧ 1 < b → 2 < a + b := Iff.rfl
example : claim9 ↔ ∀ a b : ℝ, 0 ≤ a ^ 2 + b ^ 2 := Iff.rfl
example : claim10 ↔ ∀ x : ℝ, x = 1 → x ^ 2 = 1 := Iff.rfl
example : claim11 ↔ ∀ x : ℝ, x = 2 → x ^ 2 = 4 := Iff.rfl
example : claim12 ↔ ∀ x : ℝ, x ≠ 1 ∧ x ≠ -1 → x ^ 2 ≠ 1 := Iff.rfl
example : claim13 ↔ ∀ x : ℝ, x = 1 ∨ x = -1 → x ^ 2 = 1 := Iff.rfl
example : claim14 ↔ ∀ f : ℝ → ℝ, f 0 = 1 → ∃ x ∈ Set.Icc (0 : ℝ) 1, f x = 1 := Iff.rfl
example : claim16 ↔ ∀ x ∈ Set.Icc (0 : ℝ) 1 \ {0}, 0 < x := Iff.rfl
example : claim19 ↔ ∀ x : ℝ, 1 < x → 1 < x ^ 3 := Iff.rfl
example : claim20 ↔ ∀ x : ℝ, 1 < x → 1 < x ^ 2 := Iff.rfl

/-! ## The order of quantifiers -/

example : claim24 ↔ ∀ f : ℝ → ℝ, ∃ M, ∀ x, f x < M := Iff.rfl
example : claim25 ↔ ∀ A B : Set ℝ, ∀ x ∈ A, ∃ y ∈ B, x < y := Iff.rfl
example : claim26 ↔ ∀ A B : Set ℝ, (¬∃ x ∈ A, ∀ y ∈ B, x < y) ↔ 1 ∈ A := Iff.rfl
example : claim27 ↔ ∀ a b : ℝ, ∃ k, a < k ∧ b < k := Iff.rfl
example : claim28 ↔ ∀ A B : Set ℝ, (∃ x ∈ A, 0 < x) ∨ 1 ∈ B := Iff.rfl
example : claim29 ↔ ∀ A : Set ℝ, ∀ x ∈ A, 0 < x := Iff.rfl
example : claim30 ↔ ∀ B : Set ℝ, 1 ∈ B := Iff.rfl
example : claim31 ↔ ∀ (A : Set ℝ) (b : ℝ), (∀ x ∈ A, 0 < x) ↔ 3 < b := Iff.rfl

end NaturalObjects.Statements
