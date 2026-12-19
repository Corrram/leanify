import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse of the Grothendieck precomposition comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckPrecompositionComparisonInverses/article.tex --lean tests/GapGrothendieckPrecompositionComparisonInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckPrecompositionComparisonInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckPrecompositionComparisonInverses "article.tex" "fnv1a64:df0a217aa6770d43" with GapGrothendieckPrecompositionComparisonInverses.vocabulary
