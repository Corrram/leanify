import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Chains and bundled additive units.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderSequenceData/article.tex --lean tests/GapOrderSequenceData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderSequenceData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderSequenceData "article.tex" "fnv1a64:8dd5567d56a7f666" with GapOrderSequenceData.vocabulary
