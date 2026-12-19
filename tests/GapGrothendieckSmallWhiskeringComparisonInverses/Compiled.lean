import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse of the Grothendieck universe change comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckSmallWhiskeringComparisonInverses/article.tex --lean tests/GapGrothendieckSmallWhiskeringComparisonInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckSmallWhiskeringComparisonInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckSmallWhiskeringComparisonInverses "article.tex" "fnv1a64:a0cb9e91dff24447" with GapGrothendieckSmallWhiskeringComparisonInverses.vocabulary
