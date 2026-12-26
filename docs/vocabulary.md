# Ambiguous words and symbols

Choose an explicit wording or state a convention once, before the first use.

| If you write | What is unclear | One possible edit |
| --- | --- | --- |
| increasing | Are equal values allowed? | `Throughout, increasing means non-decreasing.` |
| natural number | Does the sequence start at zero? | `By a natural number we mean a positive integer.` |
| `$A\subset B$` | May the sets be equal? | `We write $A\subset B$ if $A\subseteq B$.` |

Use these edits only if they match your intent. [Find other meanings](glossary.md)
or [choose a field](libraries.md).

## The principle: the printed text fixes the meaning

A certificate is only worth something if a reader of the PDF knows what was
certified. So Leanify never takes a meaning from anything the reader cannot see.
There are no hidden per-word annotations in the LaTeX source: an invisible
`\leanifymeaning{normal}{group theory}` would let the PDF say one thing while Lean
checks another, and "this article was leanified" would no longer tell the reader
what its theorems mean.

Every meaning is fixed by one of the following, from the most specific to the
most general; all of them are printed.

1. **The article's own definitions and conventions** come first. Besides its
   definitions (`We call a copula $C$ LTD if …`, `Let $\mathcal C$ denote the
   class of …`) an article can state which meaning it uses, in ordinary sentences:

   * `By a distribution we mean a probability distribution on $\mathbb{N}_0$.`
     (a noun: the article's own class, which takes precedence over any vocabulary
     noun with the same words);
   * `Throughout, increasing means non-decreasing.` (words that stand for other
     words in the following sentences; `strictly increasing` keeps its meaning);
   * `In this paper, positive means non-negative.`;
   * notation: `We write $\mathrm{Poi}(\lambda)$ for the Poisson distribution with
     mean $\lambda$.`, `We write $\mathcal P$ for the set of probability
     distributions on $\mathbb{N}_0$.`, `We write $a\sim b$ if $|a-b|\le1$.`,
     `We write $\langle a,b\rangle$ for $\frac{a+b}{2}$.`

   These are the sentences a careful author writes anyway, and a reader sees them.

2. **The whole phrase.** Leanify matches the longest phrase: *normal
   distribution* and *normal subgroup* are different entries, and neither is the
   adjective *normal*.

3. **The type of what the phrase is about.** An adjective applies to objects of
   one type: `$n$ is even` about an integer and `$f$ is even` about a real
   function are different entries, and the declared type of `n` or `f` (printed:
   `Let $f:\mathbb R\to\mathbb R$ …`) decides. So does the type of a notion's
   argument: `the inverse of $A$` is the inverse of a matrix for a matrix `A` and of a
   permutation for a permutation. A definition whose letter has no type yet says it with a
   noun: `We write $|G|$ for the order of a group $G$.`

4. **The fields the article names.** The vocabulary is divided into fields
   (`numbers`, `unitsquare`, `distributions`, …); within a field every phrase has at
   most one meaning. The article names the fields it uses in its preamble,
   `\usepackage[vocab={numbers,realfunctions}]{leanify}` (or a bundle of them,
   `vocab=analysis`, `vocab=math`), and `\leanifyreport` prints them with the
   verification summary (`Leanify (vocabulary: core, numbers, realfunctions): …`), so
   the printed article states its dictionary. The core
   vocabulary is always used.

5. **Otherwise Leanify refuses.** If the article's fields give a phrase two
   meanings that the steps above do not separate, the sentence is not checked and
   Leanify says so: `"bijection" has several meanings (in realfunctions and structures);
   say which is meant in the text (By a … we mean …)`. It never picks one silently.
   The same holds for the kind of an object: after `Let $X$ be normal.`, where no noun
   says what `X` is, the finding asks for one.

Words Leanify does not know are prose: the sentence is reported as not read, and
nothing about it is certified.

One declaration is not in the printed text: the list of the nouns that an article uses
*without* a meaning (`\usepackage[notions={graph}]{leanify}`,
[Writing for Leanify](writing.md#notions-that-the-article-does-not-define)). It gives a
word no meaning, so it cannot change what a sentence means. It says that the word is
left undefined, and `\leanifyreport` and every report list these words.

## Words that are ambiguous in every field

Articles use these words in two senses, whatever their field:

* *natural number*: Leanify does not read it alone. Say *non-negative integer* or
  *positive integer*, or state the convention (`By a natural number we mean a
  non-negative integer.`). The symbol $\mathbb{N}$ includes 0, as in Mathlib;
  $\mathbb{N}_0$ says so explicitly. An article whose $\mathbb{N}$ begins with 1 states
  that too (`Throughout, $\mathbb{N}$ denotes the set of positive integers.`).
* *increasing* and *decreasing* (strictly or not): the fields that have these words, such as
  `realfunctions` and `unitsquare`, read them in the weak sense, so `$f$ is increasing`
  allows equal values. The default vocabulary has these fields. Without them the words are
  not read alone. For the strict sense write *strictly increasing*, or state the convention
  (`Throughout, increasing means strictly increasing.`). An article helps its readers if it
  writes *non-decreasing* or states the convention for the weak sense, too.

## The core vocabulary

Every article is read with the core vocabulary, whatever fields it names: *real
number*, *integer*, *positive*, *negative* and *nonnegative integer*, *rational* and
*irrational number*, and the adjectives *positive*, *negative*, *nonnegative*,
*nonpositive*, *nonzero*, *rational*, *irrational* of a real number, and after the noun
*greater than*, *less than* (*larger*, *smaller*; *greater* and *less than or equal to*) a bound; *the square root of $x$*
(of `x ≥ 0`), *the absolute value*, *the square*, *the cube* and *the reciprocal of $x$* (of
`x ≠ 0`), *a square root of $x$* (any `y` with `y² = x`), and *in $S$* after the noun, of a set
of real numbers (`a real number in $(0,1)$`). So
`Let $x$ and $y$ be positive real numbers.` needs no field. The words of number
theory (*prime*, *even*, *squarefree*, the phrase *greatest common divisor*) are the field
`numbers`. (The symbol `\gcd` needs no field.) A symbol or noun that a field would read is reported with the field's
name: `unknown notation \cosh: the field hyperbolic of the vocabulary reads it`.

[How the fields supply their meanings](field-meanings.md)
