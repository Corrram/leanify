import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Associativity and units for tensor products of representations.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentationTensors/article.tex --lean tests/GapRepresentationTensors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentationTensors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentationTensors "article.tex" "fnv1a64:475767aa9e82d83e" with GapRepresentationTensors.vocabulary
