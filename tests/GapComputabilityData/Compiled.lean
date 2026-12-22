import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Turing degrees and computation on binary words.
Regenerate the pin with

    lake exe leanify prepare tests/GapComputabilityData/article.tex --lean tests/GapComputabilityData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComputabilityData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComputabilityData "article.tex" "fnv1a64:a6639f19dd2f1ebe" with GapComputabilityData.vocabulary
