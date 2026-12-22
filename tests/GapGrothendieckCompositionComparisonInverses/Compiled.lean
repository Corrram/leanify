import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse of the Grothendieck composition comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckCompositionComparisonInverses/article.tex --lean tests/GapGrothendieckCompositionComparisonInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckCompositionComparisonInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckCompositionComparisonInverses "article.tex" "fnv1a64:b9cdc26b16ccd8e6" with GapGrothendieckCompositionComparisonInverses.vocabulary
