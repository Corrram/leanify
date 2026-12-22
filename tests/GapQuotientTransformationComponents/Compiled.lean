import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A transformation descends to the quotient without changing its components.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuotientTransformationComponents/article.tex --lean tests/GapQuotientTransformationComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuotientTransformationComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuotientTransformationComponents "article.tex" "fnv1a64:eace61e89fbfefa4" with GapQuotientTransformationComponents.vocabulary
