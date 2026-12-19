import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Enumerations.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnumerationFromBijections/article.tex --lean tests/GapEnumerationFromBijections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnumerationFromBijections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnumerationFromBijections "article.tex" "fnv1a64:9b59efe8ecaf8596" with GapEnumerationFromBijections.vocabulary
