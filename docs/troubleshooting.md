# Troubleshooting

Find the first warning in the log. Correct it and run `leanify check article.tex --claims` again.
Later warnings can disappear when the first definition is understood.

## No warnings appear in the editor

Check `leanify --version` in a new terminal. Restart the editor and check
[its shell escape settings](quickstart.md#shell-escape-in-your-editor).
Run the command above directly to confirm the checker is working.

## An undefined symbol

`… is not defined: sentence not checked`

Define the symbol earlier, or fix the typo.

## Unknown notation

`unknown notation …`

The grammar does not read this command, and the article does not define it. Write the statement without it, or define it.

## A formula that can be read in two ways

`a product after a slash does not say what is below it`, `a function name before a product does not say what it applies to`, `the exponent $-1$ of a function name …`

Readers take `$x/2y$`, `$\log xy$` and `$\sin^{-1}(x)$` in two ways, and Leanify does not choose one. Write what you mean: `$x/(2y)$` or `$\frac{x}{2}y$`, `$\log(xy)$` or `$(\log x)y$`, `$\arcsin(x)$` or `$\frac{1}{\sin(x)}$`.

## A footnote to a statement

`the footnote to this sentence is not read, and the claims are made without it`

A footnote is not part of the statement that is checked. If it states a condition, move the condition into the text.

## An unknown noun

`unknown noun: …`, `not read as a noun: "…"`

The statement introduces an object by a noun phrase that is not a notion of the article or of its vocabulary. Define the notion first ([Writing for Leanify](writing.md)), or use the field of the vocabulary that has it (the finding names the field). A noun that Leanify reads where it stands (`an integer`, `there is a constant`) is never named: if the statement has no such finding, something else in it is not read.

## A word is unfamiliar

`… is not checked: Leanify cannot read its statement; no reading for "trajectory", "approach"`

The statement has words that are in no form of [Writing for Leanify](writing.md), in no phrase of the vocabulary and in no name that the article defines. A word for an object or a property is a notion to define first (or a field to name); a word of the argument (`notice`, `want`) belongs outside the statement. A statement that names no word has known words in a wording that is not read.

## Leanify stops partway through a sentence

`… is not checked: Leanify cannot read its statement; a form reads it up to "The function $…$", and none reads it with "attains its minimum on" after that`, `…; no form reads its beginning "If the generating set of …"`

Every word of the statement is known, and its wording is no form of [Writing for Leanify](writing.md). The first names the longest beginning of the first unread sentence that is a sentence of a form that is read, and the words after it: the wording to change starts there, or is the way the two parts are joined. The second: no form reads how the sentence begins

`…; it ends without a period, and a form reads it with one: write the period`

The statement or paragraph ends, or a drawing begins, before the sentence has its period.

## Nouns without a reading

`nouns without a reading: quiver, …` (last line of the check)

The article uses nouns of a subject that the vocabulary does not have. Name them in the preamble, `\usepackage[notions={quiver}]{leanify}`: each is then a kind of object of which nothing is known, and results about it can be quoted from the literature ([Writing for Leanify](writing.md#notions-that-the-article-does-not-define)).

## Extra words after a noun

`"positive integer" is read, but not the words after it ("with many divisors")`

The noun is known, and the words after it are not a modifier of the vocabulary. State them as a condition (`with $d(n)\ge2$`, `such that …`).

## Only part of a result is read

`Theorem … is not checked`, `Lemma … is only partly checked`

Rephrase the sentences with a construction from [Writing for Leanify](writing.md). In a proof, prose is fine: it asserts nothing.

## An incomplete printed proof

`the proof of … is not read completely`

The result can be checked, but it is not derived from its printed proof. Rewrite the unread sentences of the proof (`--prose` lists them), or accept a proof by other means.

## An article in several files

the article is several files

`check` reads the files it inputs. For the certificate, `lake exe leanify flatten article.tex flat.tex` writes one file.

## A stale source pin

`the article changed after …` or a stale pin

`lake exe leanify prepare article.tex --lean Compiled.lean`, then build; or `leanify certify article.tex`, which does both.

## Argued or derived?

a result is *argued*, not *derived*

A step of its proof is verified, but not by the standard tactic: the sentence skips more than a routine step. Add the intermediate step to the printed proof, or accept the longer Lean proof.

## Inconsistent hypotheses

`its hypotheses are not shown to hold together`

Prove `satisfiedK` with values for the variables (`leanify_values 1 2`, or `exact ⟨1, by norm_num⟩` after `unfold satisfiableK`). If no values exist, the statement is true for an empty reason: fix its hypotheses.

## Definedness goals

`unsolved goals` in `definedI` or `meaningfulK`

A term is not defined everywhere it is used. Restrict the domain, or give `definedness [h₁, …]` the facts it needs. It finds hypotheses (also inside `∃ z, …`, a hypothesis about another variable), instances such as `Finite V`, numeric side conditions and signs that `positivity` proves, but not facts about your definitions, such as `A x y ≠ 0` for a mean `A`.

## Missing citations

`claim K is derived in the text from its citations, but its justification … uses …`

The proof uses a result that neither the sentence nor an earlier one of its proof cites. Cite it in the text.

## A tactic fails

`linarith failed`, or any proof that will not close

Check the reading (`--claims`). If the claim is false, prove `refuteK`.
