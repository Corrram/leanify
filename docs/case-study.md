# A research article, before and after

**13 of 13 results verified. 0 of 8 printed proofs checked step by step.**
Leanify read the statements in Marcus Rockel’s paper on Chatterjee’s rank correlation.
Separate Lean proofs establish those statements. The author made edits in 39 places.

[:octicons-arrow-right-24: Open the reader of the article](https://corrram.github.io/lean-verifications/leanify/xi-tau-bounds/){ .md-button .md-button--primary }
[The files](https://github.com/Corrram/lean-verifications/tree/main/Papers/Rockel2026XiTau/Source){ .md-button }
[The diff to the preprint](https://github.com/Corrram/lean-verifications/blob/main/Papers/Rockel2026XiTau/Source/article-edits.diff){ .md-button }

## What is verified

| | |
| --- | --- |
| Results | **13 of 13 verified**: both main theorems with their sharpness and equality cases, the pairwise bound, three lemmas, two propositions and five examples |
| Claims | {{xi_claims}}, each proved in Lean, with the axioms `propext`, `Classical.choice`, `Quot.sound` |
| Definitions | {{xi_definitions}}, each shown to be well defined |
| Printed proofs | 0 of 8 derived sentence by sentence: every result is proved by a Lean proof of its own, which need not follow the printed argument |
| Sentences | 85 of 508 are read; 23 are not read (19 in proofs, 3 in the running text, 1 in an example), the others are prose |

This is the first of the [two levels](agents.md#what-fully-verified-means) of a
certificate: what the article *states* is checked, as Leanify reads it from the source.
The printed proofs are for the reader. The article's own proofs are checked in Lean too,
in the [formalization](https://github.com/Corrram/lean-verifications/tree/main/Papers/Rockel2026XiTau)
that the claims are proved from, but not as the sentences of the article.

## What changed in the text

<p data-case>Switch between <strong>Preprint</strong> and <strong>Verified</strong> to compare the same passage.
Expand the LaTeX to see the exact edit. The diff adds 187 lines and removes 180.</p>

### 1. Say what a word means

"Sharp" has no fixed meaning: Leanify cannot check a sentence that only says it. The
theorem keeps the word and adds what it means, after `that is`.

=== "Preprint"

    ```latex
    If \(C\) is a stochastically increasing bivariate copula, then
    \[ \xi(C)\leq \tau(C). \]
    Similarly, if \(C\) is stochastically decreasing, then
    \(\xi(C)\leq -\tau(C)\), and both inequalities are sharp.
    ```

=== "Verified"

    ```latex
    Every stochastically increasing bivariate copula \(C\) satisfies
    \[ \xi(C)\leq \tau(C). \]
    This bound is sharp, that is, for every \(x\in[0,1]\) there is a stochastically
    increasing bivariate copula \(C\) with \(\xi(C)=\tau(C)=x\).
    Similarly, every stochastically decreasing bivariate copula \(C\) satisfies
    \(\xi(C)\leq -\tau(C)\).
    Again the bound is sharp, that is, for every \(x\in[0,1]\) there is a
    stochastically decreasing bivariate copula \(C\) with \(\xi(C)=-\tau(C)=x\).
    ```

=== "What Leanify reads"

    ```text
    (the readings of `leanify check --claims`, with the letter C for the copula)
    claim 0: ∀ C, 𝒞(C) ∧ SI(C) ⇒ ξ(C) ≤ τ(C)
    claim 1: ∀ x ∈ [0,1], ∃ C, (𝒞(C) ∧ SI(C)) ∧ ξ(C) = τ(C) ∧ τ(C) = x
    claim 2: ∀ C, 𝒞(C) ∧ SD(C) ⇒ ξ(C) ≤ −τ(C)
    claim 3: ∀ x ∈ [0,1], ∃ C, (𝒞(C) ∧ SD(C)) ∧ ξ(C) = −τ(C) ∧ −τ(C) = x
    ```

The edit made the theorem say more than the preprint did: the sharpness is now a claim
with a proof in Lean (an ordinal sum for every `x`), not a remark.

### 2. One subject per sentence

In the preprint the second sentence begins `Similarly, if \(C\) is stochastically
decreasing`. Leanify 0.10 keeps the hypothesis of the sentence before for the same letter
and reads a claim about copulas that are both increasing and decreasing. The reading
(`leanify check --claims`) shows it at once. `Similarly, every stochastically decreasing
bivariate copula \(C\) satisfies …` opens a new statement. This was a gap of the grammar,
not a fault of the sentence. Since 0.16 the preprint's sentence is read as it is meant: a new
condition on a letter takes the place of the earlier one
([Letters that several sentences share](writing.md#letters-that-several-sentences-share)).

### 3. Hypotheses in sentences of their own

A list of hypotheses in one sentence is one hypothesis `A ∧ B ∧ C` for Lean. As separate
sentences they are separate hypotheses, which a proof can use one at a time. The
connectives keep it readable.

=== "Preprint"

    ```latex
    Let \(F\) and \(G\) be continuous distribution functions on \([0,1]\), satisfying
    \(F(0)=G(0)=0\) and \(F(1)=G(1)=1\), let \(F\) be strictly increasing, and assume
    \[ F(y)\geq G(y) \qquad \text{for all }y\in[0,1]. \]
    ```

=== "Verified"

    ```latex
    Let \(F,G\colon[0,1]\to\R\) be continuous with \(F(0)=G(0)=0\) and \(F(1)=G(1)=1\).
    Suppose that \(F\) and \(G\) are nondecreasing.
    Suppose further that \(F\) is strictly increasing.
    Suppose moreover that
    \[ F(y)\geq G(y) \qquad \text{for all }y\in[0,1]. \]
    ```

### 4. The natural statement, then the form that is read

The unit-square vocabulary has no random variables `X ∼ F`. It has a distribution
function `H` on the square, with `P_H` and `E_H` for a pair `(U_1, V_1)` that has it.
The theorem keeps the statement of the preprint and restates it after `that is`; Leanify
reads the restatement.

=== "Preprint"

    ```latex
    Let \(X\sim F\) and \(Z\sim G\) be independent.
    Then
    \[ \Prob(X>Z) \leq \frac32 \left\{ \int_0^1 F(y)(1-F(y))\de G(y)
       + \int_0^1 G(y)(1-G(y))\de F(y) \right\}. \]
    ```

=== "Verified"

    ```latex
    Let \(X\sim F\) and \(Z\sim G\) be independent, that is, let \(H\) be a
    distribution function on \([0,1]^2\) with \(H(x,z)=F(x)G(z)\) for all
    \(x,z\in[0,1]\).
    Then
    \[ \Prob(X>Z) \leq \frac32 \left\{ \int_0^1 F(y)(1-F(y))\de G(y)
       + \int_0^1 G(y)(1-G(y))\de F(y) \right\}, \]
    that is,
    \[ P_H(U_1>V_1) \leq \frac32 \left\{ \E_H\bigl[F(V_1)(1-F(V_1))\bigr]
       + \E_H\bigl[G(U_1)(1-G(U_1))\bigr] \right\}. \]
    ```

### 5. Where the statement got heavier

Two results lost the wording of the preprint, because Leanify 0.10 reads neither a family
of intervals chosen at random nor `for a.e. $u$`. They are the price of this version, and
the first things to win back.

=== "Preprint"

    ```latex
    Let \(\{I_j\}_{j\in J}\) be a finite or countable family of pairwise disjoint
    non-degenerate intervals such that \(\lambda([0,1]\setminus\bigcup_j I_j)=0\),
    and put \(p_j=\lambda(I_j)>0\).
    Consider the copula obtained as follows: choose \(j\) with probability \(p_j\),
    and conditionally on \(j\), let \(U\) and \(V\) be independent uniform random
    variables on the same interval \(I_j\).
    Then \(C\) is SI and
    \[ \xi(C)=\tau(C)=1-\sum_{j\in J}p_j^2. \]
    ```

=== "Verified"

    ```latex
    Let \(a,b\colon\mathbb{N}\to\R\) be functions with \(0\leq a_j\leq b_j\leq1\)
    for all \(j\).
    Suppose that \(\sum_{j=0}^\infty(b_j-a_j)\) converges.
    Suppose further that \(\sum_{j=0}^\infty(b_j-a_j)=1\).
    Suppose moreover that \(b_j\leq a_k\) or \(b_k\leq a_j\) for all
    \(j,k\in\mathbb{N}\) with \(j\neq k\).
    Let \(C\colon[0,1]^2\to\R\) be a function with
    \[ C(u,v)=\sum_{j=0}^\infty \begin{cases} \dfrac{\min\{\max\{u-a(j),0\},b(j)-a(j)\}\,
       \min\{\max\{v-a(j),0\},b(j)-a(j)\}}{b(j)-a(j)}, & a(j)<b(j),\\ 0, & a(j)=b(j) \end{cases} \]
    for all \(u,v\in[0,1]\).
    Then \(C\) is a stochastically increasing copula.
    Moreover,
    \[ \xi(C)=\tau(C)=1-\sum_{j=0}^\infty(b_j-a_j)^2. \]
    ```

The description with the random interval follows the proposition as a remark. In the two
lemmas of Section 5, `for a.e. $u\in(0,1)$` became `$\lambda(\{u\in[0,1]:…\})=1$`, once
per condition.

### 6. The notions, once

An appendix, *The notions in formal terms*, defines the fifteen notions that the
statements use (`𝒞`, `λ`, `Π`, `M`, `W`, the conditional distribution function, SI, SD,
LTD, RTI, LTI, RTD, `ρ`, `τ`, `ξ`) in sentences that Leanify reads
([Notions in an appendix](writing.md#notions-in-an-appendix)). Section 2 of the article
introduces them as the preprint does. The four checkerboard copulas of the examples got
names (`C_I` to `C_IV`) and their formulas, so that a sentence can say something about
them.

## What is not read

23 sentences are tried and not read. None is in the statement of a theorem, lemma or
proposition, so no result depends on them.

| Why | Sentences |
| --- | ---: |
| The article writes `h_v(t)` for the conditional distribution function, which the vocabulary reads as a function of two arguments | 6 |
| Sets of a proof whose definition is not read (`A_±`, `E_±`, `I_i`, `Q_v`, `P_v`, `B_v`) | 7 |
| The copula `C^σ` of a proof, defined in a sentence that is not read | 3 |
| Probability of random variables (`ℙ(…)`), the standard normal distribution function, a product measure, conditional laws | 5 |
| `for a.e. $u$` | 1 |
| A sentence cut after `a.e.` | 1 |

Another 252 sentences of the results and proofs are prose: Leanify does not try them. To
have the printed proofs checked sentence by sentence, the second level, all of these
would have to be read. For an article of this kind that is the work of the grammar more
than of the author.

## What it shows

* **The statements of a research article can be verified as they are printed**, with
  edits that an author can accept: most of them say something more precisely.
* **Read the reading.** The second kind of edit was found by `--claims`, not by a failed
  proof: the sentence was read, but not as it was meant.
* **Natural wording first.** An earlier version of this article was verified with
  theorems cut into bare `Suppose that …` sentences and with the natural statements moved
  into remarks. The readings of that version and of this one are the same, claim for
  claim. [Rule 7 of the protocol for agents](agents.md#the-rules) is the lesson.
