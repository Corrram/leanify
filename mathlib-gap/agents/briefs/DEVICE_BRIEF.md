# Brief: Mathlib rows said through a device (wave 1 of full Mathlib support)

Read /tmp/probe/CORE_BRIEF.md (all addenda) and /tmp/probe/AGENT_BRIEF.md (conventions, pitfalls) first; their rules
hold (own working copy, generator from LEANIFY_ROOT, nonvocab.patch for anything not generated, proofs copied, REPORT
kept up to date, no writes to /home/claude/leanify). This brief adds what is specific to this wave.

## The rows
The ledger was regenerated on 2026-12-09 (scripts/mathlib_gap.py, see its DEVICES table). About 4200 Mathlib
declarations are now `open` that used to be blocked because an argument or the result has a type the core does not bind
as an object. Column 11 (`needs`) of such a row says how it is said: `via:map(MonoidHom)`, `via:subset(Subgroup)`,
`via:bijection(Equiv)`, `via:injection(Function.Embedding)`, `via:member(Set.Elem)`, `via:sets of subsets(Filter)`.
Your rows are in the TSV named in your prompt (ledger columns: 1 rank, 2 status, 4 name, 8 uses, 11 needs, 14 sig, 15 doc,
16 module). Work in order of uses (column 8), highest first; a round ends when your time or the list ends.

## The devices (the reader binds the readable object; the meaning chooses the bundled one)
The reader already binds the readable side: `Let $H$ be a subgroup of $G$` / `an ideal of $R$` / `a submodule …` (a subset
with a property), `Let $f\colon G\to K$ be a group homomorphism` / `a linear map` / `a homeomorphism` (a map with a
property), `$x\in A$`. Check each binder you need with `leanify check` before relying on it; add the missing nouns or
adjectives of the readable side (e.g. `a filter on $X$` as a set of subsets, `an algebra homomorphism`, `an order
isomorphism`) as vocabulary entries first.
- map (bundled homomorphisms `M →* N`, `M →ₗ[R] N`, `C(X, Y)`, …): an argument `φ : M →* N` becomes a map `f : M → N`.
  Predicate: `∃ ψ : M →* N, ⇑ψ = f ∧ P ψ` (the ψ is unique, `DFunLike.coe_injective`, so ∃ and ∀ agree). Value:
  `if h : ∃ ψ : M →* N, ⇑ψ = f then F (Classical.choose h) else <default>`. A result of a bundled type is said by its
  coercion `⇑(F …)`.
- bijection / injection (`X ≃ Y`, `X ≃ₗ[R] Y`, `X ≃ₜ Y`, `X ↪ Y`): the same with `⇑e = f`.
- subset (`Subgroup G`, `Ideal R`, `Submodule R M`, …): `∃ K : Subgroup G, (K : Set G) = s ∧ P K`, values with
  `Classical.choose`, results by `(… : Set G)`.
- member (`↥A`, `Subtype p`): an element `x : X` with `x ∈ A`; a map on `↥A` is a map on `X` (its values off `A` do
  not matter: say so, and state equations only on `A`).
- sets of subsets (`Filter X`): `𝒜 : Set (Set X)` with `∃ F : Filter X, F.sets = 𝒜`.
Defaults where the hypothesis fails must be stated in the doc string (as `permOf`, `finsetOf` do). Never claim more
generality than the wrapper has.

## Throughput (this is the point of the wave)
Thousands of rows follow these patterns, so make the work mechanical: a script of yours reads your TSV, gets each
declaration's full signature (`lake env lean` on a file of `#check @Name` lines, many per file), and writes the wrapper
from a template per device; you then write the phrase (from the doc string; English an article would use), the test
claim (a short true statement with a Mathlib lemma where cheap; thin claims are acceptable but count them), and drop
rows whose template does not elaborate (mark them `stuck` with the reason). Typecheck the wrappers in batches, build the
tools once per batch, and keep each test article at 20 claims or fewer (GapDevice<letter>1, 2, …). Aim at 150 rows or more
per round.

## The gate
The main session's gate now builds only new and changed articles plus a sample when the core did not change. So stay
in the vocabulary (Types.lean, TypesModel.lean, the field files): a change of Leanify/Doc.lean, Elab.lean, … makes the
gate rebuild every certificate (about an hour). If a row needs a reader change, mark it `stuck` with the design and leave
it. Do not build anything while the main session runs a gate if you can avoid it (check `pgrep -f "mathlib_item.py gate"`).
