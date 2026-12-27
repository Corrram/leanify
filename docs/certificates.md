# Proofs and certificates

[CLI commands](reference.md) · [Reports and automation](reports.md) · [LaTeX package](latex.md) · [Web reader](web-reader.md) · [Editors and CI](editors.md)

## The Lean commands

| Command | Declares |
| --- | --- |
| `#leanify_article NS "article.tex" "fnv1a64:…" [with V]` | `NS.source` and `NS.doc`, the article and its compilation, run by Lean's evaluator. It fails if the pin does not match the file. `with V` names the vocabulary (default: the core vocabulary). With `set_option leanify.kernel true` (the audit) it also proves `NS.compiled : compileArticle NS.vocab NS.source = some NS.doc`, checked by the kernel alone. |
| `#leanify_semantics NS "article.tex" [with M]` | For every definition `I`: a Lean definition named after its symbol and `wellDefinedI`. For every claim `K`: `claimK` (what the sentence says), `meaningfulK` (every term in it is defined) and `obligationK` (its premises imply `meaningfulK ∧ claimK`). Each is tied to the compiled document by a kernel-checked `rfl` theorem. For every set of hypotheses under which claims are made: `satisfiableK`, which says that they can hold together (`K` is the first claim made under them). The model of the vocabulary is built from the names of the Lean meanings of its constants; `with M` gives a model written by hand instead. |
| `#leanify_certify NS "article.tex" using J` | `NS.certificate`, checked by the kernel, `NS.verifiedK : NS.meaningfulK ∧ NS.claimK` for every verified claim and `NS.refutedK` for every refuted one. It writes the reports below and logs a summary. |

### What `#leanify_certify` reads

In namespace `J`:

| Declaration | Type | Required |
| --- | --- | --- |
| `J.definedI` | `NS.wellDefinedI` | for every definition whose well-definedness is to be shown; a definition without it (or with `sorry` in it) is *assumed* to be well defined |
| `J.proofK` | `NS.obligationK` | for each claim to verify |
| `J.companionK` | `NS.obligationK` | instead of `J.proofK`, for a claim that the text derives (a proof sentence, a result with a compiled proof) and that is proved otherwise: from a formalization of the result, when the sentences it rests on are not read. The claim is reported as `companion`, and its justification is not audited against its citations |
| `J.refuteK` | `NS.meaningfulK ∧ ¬ NS.claimK` | for a claim that is false as stated |
| `J.satisfiedK` | `NS.satisfiableK` | for a result to be *derived*: the hypotheses of claim `K` can hold together |

A claim is verified when it has a proof without `sorry` and every claim it rests
on is verified. A claim the text derives (a proof step, or a result whose proof
compiled) is audited: its proof may use Lean, mathlib, Leanify, the compiled
article and helper declarations of the justification modules, which are audited
in turn. It may not use the justification (`J.proofN`, `J.refuteN`) of a claim
that is not among its premises, directly or through a helper: its premises are
the hypotheses of its obligation, and another result has to be cited in the
text. The certificate and every refutation may use only the axioms
`propext`, `Classical.choice` and `Quot.sound`, and the axioms for what the article assumes:
`NS.Quoted.claimK` for a result that it quotes, and `NS.Assumed.wellDefinedI` as below.

### Definitions that are assumed to be well defined

That a definition is well defined can be a theorem of its own: an integral needs an
integrable integrand, a supremum a bounded set, an inverse a bijection. A reader takes
these for granted, and their Lean proofs are often the longest part of a certificate.
So a definition without a proof `J.definedI` (or with `sorry` in it) does not stop the
certificate: the axiom `NS.Assumed.wellDefinedI` stands for the proof, as
`NS.Quoted.claimK` stands for a quoted result. The certificate then holds *given* that
these definitions are well defined. The build names them (`3 definitions are assumed to
be well defined: 6 (R), …`), the summary and the reports count them apart (`33 definitions well
defined, 3 assumed to be`), and in `article.leanify.json` their `justification` is the
axiom. An article is fully certified when no definition is assumed.

### What a verified claim does not say

Four things are reported next to the status of a claim, because a proof without
`sorry` does not show them.

**The claim is the claim of the text.** A claim is read with the variables and
hypotheses of the sentences before it in its result or proof (in a proof: also
those of the statement). If one of these sentences is not read, the reading has
only what the other sentences say. It may lack a hypothesis (`Suppose moreover
that …`, not read), and it may keep one that the text has ended: a supposition
after the unread sentence that states the contradiction, or the first case after
an unread `In the other case, …`. The claim as read is then not what the text
claims at that place, and a proof of it shows less than it seems: under a
supposition that cannot hold, the conclusion of the proof is true for an empty
reason. Leanify cannot know what an unread sentence says, so it reports every
such claim: `after` lists the sentences in question, `leanify check --claims`
names their lines, and the summaries count a verified claim of this kind apart,
as *verified as read*. The result itself is not affected where its mark is
already cautious: a statement with an unread sentence is *partly checked*, and a
result is *derived* only from a proof that is read completely.

The list does not have the unread sentences of the running text. Where such a sentence
introduces a letter (`Let $M$ be the wibble of $G$.`), a result that uses `M` is refused, and
not read about a new `M` ([Letters that nothing
introduces](writing.md#letters-that-nothing-introduces)). Any other condition that only an
unread sentence of the running text states is not in the claims. The common ones are findings: a
convention about all objects of a kind (`Throughout, all groups are finite.`), at each result that
introduces such an object without the words, one about all letters (`All variables are positive.`),
at each result that does not say what its letters are, and an assumption about a letter that the
text has introduced (`Assume that $c$ is a wibble.`). State them in each result.

**No words are passed over.** A claim is made without the words that state nothing a claim can say, such
as a reason in words or an informal statement before `that is`. The report lists them at the
result, and the summary has their number
([Words that no claim says](writing.md#words-that-no-claim-says)).

**The hypotheses can hold.** A statement `for every x with P(x), Q(x)` is true
if no `x` has `P`: a mistyped hypothesis (`$0<x<0$`) makes every conclusion
provable. The same holds for a step of a proof: under an assumption or a case
that cannot occur, it is true whatever it says, and was not checked. For a claim
`∀ x, P x → ∀ y, R x y → Q x y`, `satisfiableK` is `∃ x, P x ∧ ∃ y, R x y`. It is
stated once for each set of hypotheses, for the first claim `K` made under them.
With a proof `J.satisfiedK` of it the report says that the hypotheses hold
together (`"hypotheses": "shown"`), otherwise that this is not shown (`"open"`).
It is not asked of the claims that a proof makes under a hypothesis it refutes
(`Suppose, for contradiction, …`, and what a contradiction ends): those
hypotheses are not meant to hold, and that is their point.

**The step is small.** A proof in the article is checked step by step, but
nothing in Lean bounds what one step may do: a justification can be a hundred
lines that prove the theorem again, next to the printed argument and not
through it. So `#leanify_certify` tries one fixed tactic,
[`leanify_step`](#tactics), on every claim that the text derives. A claim that
it closes is a `standard` step: the sentence follows from the results it cites
by routine algebra and logic, as a reader expects of one sentence of a proof.
Any other verified claim is an `argument`: true, proved from the cited results
only, but by a longer Lean proof that is not in the article. The report counts
both, and `leanify_diagnostics.py --standard` lists the arguments.

A result is *derived* when every sentence of it and of its proof is read, every
claim is proved from what it cites, every step is standard, and the hypotheses of
every claim are shown to hold together. With a step that is an argument, or with
hypotheses that are not shown to hold together, it is *argued*: proved, with a
reservation that the report names.

### Tactics

| Tactic | Does |
| --- | --- |
| `intro_premises` | Unfolds `obligationK` and introduces every premise `J` as `mJ : meaningfulJ` and `cJ : claimJ`. |
| `definedness [h₁, …]` | Proves a definedness condition (`meaningfulK`, `wellDefinedI`): divisions by nonzero terms, arguments in their domains. Its leaves are hypotheses, numeric side conditions, bounds of points of an interval, products and powers that are not zero, a strict case or its endpoint (from the weak inequality), a witness that a hypothesis gives, a value of a definition of the article in each of its cases, and the facts of the vocabulary (`leanify_facts`). It also proves `∃ (_ : Finite V), φ` (a type that the result asks to be finite) from a hypothesis or an instance, and finds an object that several hypotheses speak of. Give it the facts it cannot find. |
| `leanify_part` | Closes a goal that is a side of a hypothesis: of the conjunction that the hypothesis is once its definitions are unfolded (that `C` is a distribution function, from the hypothesis that `C` is a copula of the article). `definedness` uses it. |
| `leanify_facts` | Closes a leaf of a definedness condition with a fact of the model of the vocabulary. A library gives its rules with `macro_rules`; `definedness` uses it. For the unit square: an integral against a distribution function `F` of an expression in `F` and the coordinates that `fun_prop` finds measurable and `nlinarith` bounds by `4`, and the probability of a comparison of two expressions in the terms of a sample (`leanify_sample_event`). Also for the unit square: a continuous function on `[0,1]` is integrable, a continuous function on the square is integrable for a coupling, `Y Z` and `Y F_Y(Y)` are integrable for a joint law with an integrable `Y`, a graph `{x : (x, T(x)) ∈ A}` of a Borel map is a Borel set, and a function given by cases on comparisons with continuous cases is interval integrable (`leanify_piecewise`). An article adds its own rules the same way (that its named copulas are copulas, say). |
| `leanify_points`, `leanify_pinch`, `leanify_neq`, `leanify_unfold`, `leanify_arith` | The steps of `definedness` for arithmetic leaves: the bounds `0 ≤ x ≤ 1` of the points of an interval with `linarith`; two cases that meet in a point (`x ≤ c` and `c ≤ x` give `x = c`, then computation); an excluded point that the bounds force; the definitions of the article unfolded one level; and `linarith`, `positivity`, or `nlinarith` with the quotients cleared. |
| `leanify_sample_fun`, `leanify_sample_event` | (unit square) Prove that an expression in the terms `U_i`, `V_i` of a sample is a measurable function of the sample, and that a comparison (`<`, `≤`) of two such expressions is a measurable set of samples: sums, differences, products, quotients, maxima, minima, absolute values, powers, finite sums and case distinctions between such expressions. |
| `leanify_values v₁ v₂ …` | Proves `satisfiableK` with these values for the variables of the statement, in the order of the text (the last value serves every further variable), if its hypotheses then follow by computation. |
| `leanify_counter v₁ v₂ …` | Proves `refuteK : meaningfulK ∧ ¬ claimK` with these values for the variables of the claim, in the order of the text (the last value serves every further variable), if its hypotheses then hold and its conclusion fails, both by computation: the claim is false as it is read, at these values. |
| `leanify_step` | Proves an obligation whose claim follows from its premises by routine steps: it introduces the premises and the variables and hypotheses of the claim, takes each premise at them (a lemma about every positive `x` at `x` and at `y`), splits conjunctions, adds what a reader uses about integers without saying so (sums, differences and products of integers are integers, and `a < b` gives `a + 1 ≤ b`), uses a hypothesis `A → B` whose `A` follows at once, and closes the goal with `assumption`, `linarith`, `positivity`, `ring`, `field_simp; ring`, `norm_num` or `simp` with the article's definitions, the two directions of an equivalence by `linarith` or `nlinarith`, `nlinarith`, `grind`, `aesop` or `tauto`. It uses no other lemma of mathlib by name: a step that needs one (a rule for real powers, a named inequality) is an `argument`. Every closer has a budget of its own, so what the tactic proves does not depend on the limits of the file it is used in. It is the measure of a `standard` step, so it is fixed for a version of Leanify. |
| `leanify_int` | Proves that a real number is an integer: a hypothesis, a numeral, or a sum, difference, product, negative or power of integers. |

### Facts of the unit square for proofs

`Leanify/Library/UnitSquareModel.lean` proves what the proofs of an article about copulas
and couplings use about the meanings of the vocabulary, so that a proof (or a bridge to a
formalization of the results) does not unfold them:

| Fact | Says |
| --- | --- |
| `measureOfSetFn_prob`, `measureOfSetFn_apply`, `measureOfSetFn_eq` | a set function that is a probability measure is the measure `measureOfSetFn` on Borel sets, and that measure is unique |
| `measureOfSetFn_map_fst`, `measureOfSetFn_map_snd` | the marginals of a coupling are Lebesgue measure |
| `couplingOfCopula_isCoupling`, `copulaOfCoupling_isCopula` | the coupling of a copula is a coupling, the copula of a coupling is a copula |
| `copulaOfCoupling_couplingOfCopula`, `couplingOfCopula_copulaOfCoupling` | the two determine each other |
| `couplingExpectation_couplingOfCopula` | an expectation for the coupling of `C` is an integral against the measure of `C` at the reflected point |
| `graph_probMeasure2`, `graph_measUniformMarginals`, `lebesguePreserving_of_graph` (and `'` for `(T(Z), Z)`) | the law of `(X, T(X))` for a Borel map `T` is a probability measure; it is a coupling exactly when `T` preserves Lebesgue measure |
| `couplingExpectation_graph` | an expectation for the law of `(X, T(X))` is `∫ f(x, T(x)) dx` |
| `measureOfJoint_prob`, `measureOfJoint_apply`, `jointDistFn_eq_cdf`, `jointUniformSecond_measurePreserving` | a joint law of a real variable and a point of `[0,1]`: its measure, the distribution function of the first variable as a `cdf`, and the uniform second variable as a measure-preserving map |
| `Leanify.Prelude.limAt_eq`, `limAtConv_of` | a limit at a point from a limit along the punctured domain |
| `Leanify.Prelude.intervalIntegrable_ite` | a function given by cases on a Borel condition is interval integrable when its cases are |

### Options

| Option | Effect |
| --- | --- |
| `set_option leanify.kernel true` | The audit: `#leanify_article` proves every stage of the compilation with the kernel (`leanify audit` runs it). |
| `set_option leanify.chunk n` | In the audit: sentences per kernel-checked chunk of the compilation. |
| `set_option leanify.timing "file"` | Appends the time of every stage of `#leanify_article` to `file`. |
| `set_option leanify.steps false` | `#leanify_certify` does not try `leanify_step` on the derived claims (faster; the report then leaves the step size empty). |

`init` writes `set_option maxRecDepth 100000` and `set_option maxHeartbeats 0`
before `#leanify_article`: the literals of a long article need them.
