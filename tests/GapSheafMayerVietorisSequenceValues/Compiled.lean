import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of the Mayer Vietoris sequence from the extension sequence.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafMayerVietorisSequenceValues/article.tex --lean tests/GapSheafMayerVietorisSequenceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafMayerVietorisSequenceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafMayerVietorisSequenceValues "article.tex" "fnv1a64:f76f0896f86a6372" with GapSheafMayerVietorisSequenceValues.vocabulary
