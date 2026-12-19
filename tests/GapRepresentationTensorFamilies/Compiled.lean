import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Distribution over indexed families.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentationTensorFamilies/article.tex --lean tests/GapRepresentationTensorFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentationTensorFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentationTensorFamilies "article.tex" "fnv1a64:29260352a63027dc" with GapRepresentationTensorFamilies.vocabulary
