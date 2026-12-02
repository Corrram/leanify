import TypeSeqs.Article
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith

/-! # Proofs of the claims of `article.tex`

A sequence in a type `X` is a variable `x : ℝ → X`, and its notions are Mathlib's of the
sequence `fun n : ℕ => x n` (`Leanify/Library/TypesModel.lean`), so every claim is proved by
Mathlib's lemma about that sequence.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace TypeSeqs.Proofs
open TypeSeqs Leanify.Types Leanify.Prelude Filter Topology

/-! ## Sequences in a metric space -/

theorem proof0 : obligation0 := ⟨True.intro, fun _ _ _ ⟨_, h⟩ => Filter.Tendsto.cauchySeq h⟩
theorem proof1 : obligation1 := ⟨True.intro, fun _ _ _ ⟨_, h⟩ => Filter.Tendsto.cauchySeq h⟩
theorem proof2 : obligation2 := ⟨True.intro, fun _ _ _ _ h => cauchySeq_tendsto_of_complete h⟩
theorem proof3 : obligation3 := ⟨True.intro, fun _ _ _ h => CauchySeq.isBounded_range h⟩
/-- A sequence in a compact space has a convergent subsequence; its indices `φ : ℕ → ℕ` as a
function of the numbers are `r ↦ φ ⌊r⌋`. -/
theorem proof4 : obligation4 := ⟨True.intro, fun X _ _ x => by
  obtain ⟨a, φ, hφ, h⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => x (n : ℝ))
  refine ⟨fun r => (φ ⌊r⌋₊ : ℝ), fun p _ => ⟨φ ⌊p⌋₊, rfl⟩, ?_, a, ?_⟩
  · rintro p ⟨k, rfl⟩
    have h1 : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
      have : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [this, Nat.floor_natCast]
    show ((φ ⌊(k : ℝ)⌋₊ : ℕ) : ℝ) < ((φ ⌊(k : ℝ) + 1⌋₊ : ℕ) : ℝ)
    rw [h1, Nat.floor_natCast]
    exact_mod_cast hφ (Nat.lt_succ_self k)
  · show Tendsto (fun n : ℕ => x ((φ ⌊(n : ℝ)⌋₊ : ℕ) : ℝ)) atTop (𝓝 a)
    simpa [Function.comp_def, Nat.floor_natCast] using h⟩
theorem proof5 : obligation5 := ⟨True.intro, fun X _ x a => by
  show Tendsto (fun n : ℕ => x (n : ℝ)) atTop (𝓝 a) ↔ _
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, ?_⟩
    rintro w ⟨⟨k, rfl⟩, hk⟩
    refine ⟨⟨k, rfl⟩, ?_⟩
    have := hN k (by exact_mod_cast hk)
    rwa [sub_zero, abs_of_nonneg dist_nonneg]
  · intro h ε hε
    obtain ⟨q, hq⟩ := h ε hε
    refine ⟨⌈q⌉₊, fun n hn => ?_⟩
    have hqn : q ≤ (n : ℝ) := le_trans (Nat.le_ceil q) (by exact_mod_cast hn)
    have := (hq n ⟨⟨n, rfl⟩, hqn⟩).2
    rwa [sub_zero, abs_of_nonneg dist_nonneg] at this⟩
theorem proof6 : obligation6 := ⟨fun _ _ _ _ _ _ _ _ _ _ h => h.1, fun X _ x a ε hε h => by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h ε hε
  refine ⟨(N : ℝ) + 1, ⟨⟨(N : ℤ) + 1, by push_cast; rfl⟩, by positivity⟩, ?_⟩
  rintro w ⟨⟨k, rfl⟩, hk⟩
  have hk' : N + 1 ≤ k := by exact_mod_cast hk
  exact hN k (by omega)⟩
theorem proof7 : obligation7 := ⟨True.intro, fun _ _ _ _ _ h => cauchySeq_tendsto_of_complete h⟩

/-! ## Limits in a topological space -/

theorem proof8 : obligation8 := ⟨fun _ _ _ _ _ h => h, fun X _ x a hx => by
  have : (fun n : ℕ => x (n : ℝ)) = fun _ => a := funext fun n => hx n ⟨n, rfl⟩
  show Tendsto (fun n : ℕ => x (n : ℝ)) atTop (𝓝 a)
  rw [this]
  exact tendsto_const_nhds⟩
theorem proof9 : obligation9 := ⟨True.intro, fun _ _ _ _ _ _ ⟨h1, h2⟩ => tendsto_nhds_unique h1 h2⟩
theorem proof10 : obligation10 := ⟨True.intro, fun _ _ _ _ _ hf _ a h => (hf.tendsto a).comp h⟩
theorem proof11 : obligation11 := ⟨True.intro, fun _ _ _ hA _ hx _ h =>
  hA.mem_of_tendsto h (Filter.Eventually.of_forall fun n => hx n ⟨n, rfl⟩)⟩
theorem proof12 : obligation12 := ⟨True.intro, fun _ _ _ _ h => Filter.Tendsto.cauchySeq h⟩
theorem proof13 : obligation13 := ⟨True.intro, fun _ _ _ _ a h => ⟨a, h⟩⟩

/-! ## Sequences in a normed space -/

theorem proof14 : obligation14 := ⟨True.intro, fun _ _ _ _ _ _ _ ⟨h1, h2⟩ => Filter.Tendsto.add h1 h2⟩
theorem proof15 : obligation15 := ⟨True.intro, fun X _ _ x h ε hε => by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h ε hε
  refine ⟨N, ?_⟩
  rintro w ⟨⟨k, rfl⟩, hk⟩
  refine ⟨⟨k, rfl⟩, ?_⟩
  have h1 := hN k (by exact_mod_cast hk)
  rw [dist_zero_right] at h1
  rwa [sub_zero, abs_of_nonneg (norm_nonneg _)]⟩

end TypeSeqs.Proofs
