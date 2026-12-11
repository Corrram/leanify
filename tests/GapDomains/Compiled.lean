import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`), segment B, round 2: euclidean domains and more classes: greatest common divisors, quotients and remainders, normalization, involutive and distributive negation, cancellative and Dedekind-finite monoids, Lie ring modules, additive actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapDomains/article.tex --lean tests/GapDomains/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDomains.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDomains "article.tex" "fnv1a64:2d9196da96d98862" with GapDomains.vocabulary
