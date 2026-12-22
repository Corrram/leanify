import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extracting a witness from double negation.
Regenerate the pin with

    lake exe leanify prepare tests/GapWitnessExtractionData/article.tex --lean tests/GapWitnessExtractionData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWitnessExtractionData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWitnessExtractionData "article.tex" "fnv1a64:d3ec24bb175ff105" with GapWitnessExtractionData.vocabulary
