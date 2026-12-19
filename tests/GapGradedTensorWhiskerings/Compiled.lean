import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring a graded tensor map into two whiskerings.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedTensorWhiskerings/article.tex --lean tests/GapGradedTensorWhiskerings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedTensorWhiskerings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedTensorWhiskerings "article.tex" "fnv1a64:6813c3020454461a" with GapGradedTensorWhiskerings.vocabulary
