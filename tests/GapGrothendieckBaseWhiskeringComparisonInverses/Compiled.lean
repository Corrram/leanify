import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse of the Grothendieck base whiskering comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckBaseWhiskeringComparisonInverses/article.tex --lean tests/GapGrothendieckBaseWhiskeringComparisonInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckBaseWhiskeringComparisonInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckBaseWhiskeringComparisonInverses "article.tex" "fnv1a64:18de15c95e758f66" with GapGrothendieckBaseWhiskeringComparisonInverses.vocabulary
