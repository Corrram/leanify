import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): magmas with and without an identity element, affine monoids, residuations in quantales, right divisors, Bezout coefficients, cancellative actions, pre-Lie and Lie-admissible algebras, modules without zero scalar divisors, point reflections and self-adjoint decompositions.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoids3/article.tex --lean tests/GapMonoids3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoids3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoids3 "article.tex" "fnv1a64:1e25d5e8522787df" with GapMonoids3.vocabulary
