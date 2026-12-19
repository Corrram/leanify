# Can an author check an existing paper with small edits?

## Follow-up with Leanify 0.15.2

**One complete graph remark has a companion proof in a pinned excerpt.**
None of the six unchanged articles yields a theorem claim. The sample
still falls far short of the three-step goal.

I ran the same six sources at each checkpoint, with the package alone
and with the original edits too. The counts below are for the unedited
articles. A compiled introduction alone proves nothing. Every row has
zero complete printed proofs out of 72. The [per-paper counts](arxiv-checkpoints.tsv)
include a second sample of six papers drawn before the changes, two
more per category from the same lists, with seed 20261219.

| Checkpoint | Warnings | Result sentences read | Definitions | Holdout result sentences read |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 246 | 2 / 459 | 2 | 6 / 256 |
| P0, definition guard | 246 | 2 / 459 | 1 | 5 / 256 |
| P1, boundaries | 251 | 2 / 459 | 1 | 5 / 258 |
| P2, attributes and hypothesis sources | 250 | 3 / 459 | 1 | 5 / 258 |
| P3, first warning and trial edit | 250 | 3 / 459 | 1 | 5 / 258 |
| P4, coloring vocabulary and log safeguard | 262 | 3 / 459 | 1 | 5 / 258 |
| P5, scratch checks | 262 | 3 / 459 | 1 | 5 / 258 |

P0 removed the conditional zero definition below. It also refused two
holdout definitions. One begins with “Otherwise”. The other is a named
function defined by a series (2505.02973, line 252), a coverage
regression. The holdout produced no claims and 116 warnings throughout.
I kept it out of grammar tuning.

P1 removed the need to edit 21 pairs of display delimiters and the
period on line 247. The code-tree definition now covers lines 368–372.
P2 removed a binder rewrite on line 145. The compact and expanded
binders give identical core terms in the graph and absolute-value
controls. By P2 the original edit set still gave five compiled
introductions. The count on unedited articles had risen by one.
I also corrected P0's handling of explanatory prose and participles
during the P2 regression pass.

### What the first blocker tells the author

The [first-warning tool](../scripts/leanify_first.py) reports the source
and explicitly linked results. One proposed rephrasing per paper passed
through the trial process. Only removing the parenthetical abbreviation
“(iid)” while keeping the full phrase reduced warnings (36 to 35)
and passed the reading checks. No change was applied to an original.

| Paper | First warning | Whole result attempted and remaining issue |
| --- | --- | --- |
| 2505.01349 | 148, undeclared group | Proposition at 258 needs a Brauer relation in a specified group. |
| 2505.01739 | 166, random-variable declaration | Proposition at 254 needs a copy of a family of random variables. |
| 2505.02150 | 104, Hamiltonian connectivity | Lemma at 231 needs fault-tolerant connectivity, with its cited result kept explicit. |
| 2505.02768 | 128, bound with undefined notation | Remark at 258 is checked in the excerpt below. |
| 2505.04213 | 235, prime power | Theorem at 245 needs the Drinfeld module and its coefficient field. |
| 2505.04801 | 269, ambiguous inclusion | Lemma at 269 still needs a choice of inclusion and meanings for the geometric quantities. |

### A complete result after clarification

The [test article](../tests/Colorings/article.tex) keeps the statement of
the remark from 2505.02768. It changes two operator declarations to
`\newcommand` with the same symbol bodies (operator spacing may change)
and introduces the two number names in separate printed sentences.
The [field model](../Leanify/Library/GraphsModel.lean) formalizes the
definitions on lines 109–117. A color occurs once on each connected
subgraph in a centered coloring. Each simple path gives such a subgraph.
Using a different color for each vertex shows that both minima exist,
including on the empty graph. The [certificate](../tests/Colorings/Certified.lean)
checks both definitions and the inequality for every finite simple graph.
It has no hypotheses to discharge. The proof is a companion proof.
The paper's prose definitions and its printed argument have not been
automatically checked.

With those four edits in the full article, 93 warnings remain. Of three
claims, only the remark is in a completely read result. Another uses
an unread definition of a caterpillar in a partly read result. The
proof step follows eight unread sentences. Neither counts as verified.
A fourth candidate was rejected on review. Line 216 specifies binary
logarithms, so interpreting `\log` as natural log would change the
claim. The new guard refuses that default, exposing twelve additional
warnings in the unchanged paper.

### Replay

Run the [trial](../scripts/arxiv_trial.py) as described below, adding
`--colorings` for the graph clarification or `--holdout` for the separate
comparison directory. For the two arithmetic experiments use

```sh
python scripts/arxiv_trial.py DIR --scratch-plan > plan.json
python scripts/leanify_scratch.py plan.json
```

Review the original lines, each proposed assumption and the compiled
obligations. Repeat the second command with `--confirm DIGEST --out scratch`.
For this plan the [companion proofs](../scripts/arxiv_step_proofs.lean)
can be copied into that new directory next to `article.tex` and run with
`lake env lean scratch/arxiv_step_proofs.lean`. The pinned preview reproduced
the two proofs and one refutation below. Both sets of assumptions have
witnesses. None of these local results certifies or refutes a parent theorem.

## Original evaluation

**Leanify 0.15.1, commit `2d6fd7b1f`.** Six arXiv papers, three passes per paper.
The [published workflow](https://corrram.github.io/leanify/#three-steps) promises a short path from ordinary LaTeX to checked statements.
In this sample **no complete paper produced even one theorem claim**. The first engineering priority is to protect the meaning of definitions. A second priority is to make the first useful proof possible without rewriting the surrounding article.

## What happened on the original files

I used Python's `random.Random(40)` once. In order, I took the first 50 abstract links on each May 2025 listing for [math.CO](https://arxiv.org/list/math.CO/2025-05), [math.NT](https://arxiv.org/list/math.NT/2025-05) and [math.PR](https://arxiv.org/list/math.PR/2025-05). I drew `sample(ids, 5)` per listing and used the first two draws in each. All six had single-file TeX sources. No papers were replaced. This small, stratified sample says little about other fields or months.

I ran the local checker with `--json --claims --prose` on the original source, on a copy with only `\usepackage{leanify}` added, and on a copy with one targeted edit experiment per paper. This tests the source checker. I did not run downloaded TeX, check PDF layout or test shell escape. The first two passes agreed on all counts below.

| Paper and original line | Result sentences compiled / seen | Warnings before → after | What I changed and what remained |
|---|---:|---:|---|
| [Brauer’s class number formula](https://arxiv.org/abs/2505.01349), 155 | 0 / 97 | 54 → 54 | Put the coefficient ring after “module over”. The ring and torsion notation still needed context. |
| [Stochastic dominance](https://arxiv.org/abs/2505.01739), 296 | 0 / 99 | 36 → 37 | Split a distribution function from the condition on its essential infimum. The new binder failed and the condition stayed prose. |
| [Bcube path covers](https://arxiv.org/abs/2505.02150), 232 | 0 / 34 | 25 → 25 | Put a vertex count into math mode and used “on … vertices”. The quoted lemma and the fault-tolerance predicate still blocked the result. |
| [Linear colorings](https://arxiv.org/abs/2505.02768), 145 | 2 / 77 | 85 → 84 | Split one degree-qualified tree binder into three sentences. All three compiled. The comparison between two coloring parameters remained unread. |
| [Zsigmondy bounds](https://arxiv.org/abs/2505.04213), 247 | 0 / 29 | 26 → 27 | Moved a period outside math mode. Two sentences emerged where there was one. The coprimality condition and the set of places still failed to compile. |
| [Random code trees](https://arxiv.org/abs/2505.04801), 368–373 | 0 / 123 | 20 → 21 | Expanded a fixed environment alias at 21 display pairs. A definition split into three fragments became one sentence, still unread. |

The checker counted **2 of 459 result sentences** as compiled, both introductions of objects. Its result bucket includes remarks and examples. Restricting the count to theorem, lemma, proposition, corollary and definition environments gives **2 of 267**. It counted **0 of 72** proof blocks as completely read. There were two definitions in running text, one of which needs the safety check below.

The edited copies produced 5 compiled result sentences out of 458, zero claims and 248 warnings, up from 246. An edit can change the number of sentences. Splitting a sentence can expose a second problem. Neither a warning count nor a sentence count alone measures progress toward a checked theorem. I stopped before inventing meanings for the authors' notation or replacing their main results with easier ones. This was a bounded editing trial, not an exhaustive attempt at formalization.

## Where the reading can change the mathematics

In the [code-tree article](https://arxiv.org/abs/2505.04801) around source line 342, a zero value is assigned conditionally. In an isolated reproduction with the indexed symbol and an empty-set condition, the generated Lean definition was simply zero. I reduced it further to this input.

```latex
We also set $d:=0$ if $1=2$.
\begin{lemma}
Then $d=0$.
\end{lemma}
```

The compiler emitted `d : ℝ := 0`, `wellDefined0 := True`, `meaningful0 := True` and `claim0 := d = 0`. Removing “also” caused the checker to refuse the definition. A false condition cannot license an unconditional definition. This is a compiler issue. It does not show that the paper states a false theorem.

The first place to inspect is the embedded-definition fallback `Flex` in [Doc.lean](../Leanify/Doc.lean). Its local `defSent` can reconstruct `set` plus a formula. A kernel audit can confirm that this is exactly what the compiler computed. Only a separate comparison with the intended guarded reading can detect that the compiler left words out.

## Where the author did unnecessary work

**One graph hypothesis, eight wordings.** I appended the same simple probe conclusion, `3\le\Delta`, to each wording and ran `--vocab graphs`. Two forms preserved the tree, the equality between its maximum degree and the named variable, and the bound. Both required a separate sentence for the bound and an explicit repetition of the tree name. The original, changing “of” to “with”, or moving only the bound failed. Two apparent claims came after unread text. I excluded them. The successful reading gives a regression target for the natural wording.

**One macro, 42 substitutions.** The code-tree author defines `\def\eq{equation}` once. Expanding it manually at 21 starts and 21 ends fixed a visible sentence boundary. It did not define random code trees. The compiler should handle this kind of literal alias once, while preserving the original locations. The stochastic-dominance source also redefines math delimiters. Those require a separate ambiguity check.

**A mathematical assumption versus a parser workaround.** Stating which ring is in scope or what a paper-specific invariant means can be necessary. Repeating the same declaration in each lemma, spelling out every macro, or replacing “its” with the same object name is avoidable when the earlier text uniquely determines the reading.

## What reached Lean

No full-paper claim was ready to prove. I extracted two local arithmetic inferences, made their inputs explicit in a separate article and used Leanify to generate the obligations. These companion proofs check only the arithmetic. They do not prove the graph hypotheses, the surrounding results or the authors' printed proofs.

* In [Linear colorings](https://arxiv.org/abs/2505.02768), lines 690 and 805–808, the bounds `m ≤ n`, `3 ≤ n` and `n ≤ k ≤ 3` imply `m ≤ n = k = 3`. Lean proved this implication.
* In [Bcube path covers](https://arxiv.org/abs/2505.02150), lines 258–273, 396 and 400, take the dimension-k fault count `f` to satisfy `0 ≤ f ≤ 4^k − 5` for integer `k ≥ 2`. Replacing `f` by its upper bound in a subtraction gives a **lower bound**. The printed equality requires an additional saturation assumption. At `k = 2`, `f = 0`, the two sides are 26 and 15. Lean refuted the equality under these numerical hypotheses and proved the chain with the first equality changed to `≥`. A worst-case reduction could also justify a separate calculation at the maximum. This test makes no assertion about whether the graph theorem holds.

The resulting certificate had two verified statements, one refutation, zero unverified statements and witnesses for both sets of hypotheses. The kernel audit passed. Both checks used only `propext`, `Classical.choice` and `Quot.sound`.

## Proposed implementation order

| Priority | Work | Acceptance test |
|---|---|---|
| 0. Preserve conditions | Check every consumed span in the definition fallback. If any condition, exception or domain remains unread, refuse the definition and flag dependent claims. Show the guard in the reading. | Pair “set” and “also set” with true, false, undefined and indexed conditions. Compare generated Lean with hand-written expectations. No unconditional fallback. Run kernel audits and review changed readings. |
| 1. Recover sentence boundaries | Resolve literal environment aliases, preserve display and label spans, and test punctuation on either side of math delimiters. Keep ambiguous redefinitions visible. | All 21 alias pairs work without source edits. The code-tree definition has one complete source span. The two sentences on line 247 stay separate. |
| 2. Carry context into results | Extend the existing noun and modifier grammar for named attributes with bounds. Resolve a possessive only when the type and scope give one referent. Print where each inherited hypothesis came from. | Read the graph binder in its original form with the same Lean meaning as the expanded control. Reject ambiguous owners. Never count claims marked as following unread text as complete. |
| 3. Make the first warning actionable | Group dependent errors under the earliest missing declaration. Show its source span, affected results, and one tried repair. Distinguish an unsupported concept from an ambiguous author choice. | An author can identify the first blocker for each paper. A verified suggestion must improve a fresh check and preserve previously read claims. |
| 4. Close a whole result | Start with the graph papers. Trace the authors' coloring definitions and paths through to one complete result, including domains and satisfiable hypotheses. Use field data and the article’s definitions. Then attempt one result in each other field. | Report the number of unchanged complete results, results needing clarifications, and results proved. Keep companion proofs separate from sentence-level derivations. No placeholder vocabulary or silent citations. |
| 5. Check local steps while wider work continues | Offer a scratch view that selects a step, lists every imported assumption and its source, and lets the author confirm the exact obligation. Keep the parent result unchecked until all dependencies are verified. | Reproduce the two arithmetic experiments with their dependency lists. The refutation identifies the first incorrect equality and never marks the parent theorem false on that basis alone. |

For the next evaluation, freeze the six originals and draw a fresh holdout before changing the grammar. Count distinct changed source locations, clarifications of genuine ambiguity, repeated mechanical changes, and time to the first complete result. Review every newly accepted reading side by side with its source. A lost hypothesis or condition blocks release even if coverage increases.

## Reproduction

The [replay script](../scripts/arxiv_trial.py) lists the exact filenames, SHA-256 digests and edits. Unpack each arXiv source into `DIR/ID/` and run `python scripts/arxiv_trial.py DIR` from a built checkout. It rejects changed source files, runs the three passes in temporary storage and prints the counts. The script does not fetch or execute the articles. It replays the whole-paper measurements only.
