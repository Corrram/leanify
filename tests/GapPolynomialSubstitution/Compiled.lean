import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Substitution in several variables.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolynomialSubstitution/article.tex --lean tests/GapPolynomialSubstitution/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolynomialSubstitution.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolynomialSubstitution "article.tex" "fnv1a64:a08872e429451d0d" with GapPolynomialSubstitution.vocabulary
