import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a natural transformation extended to the Karoubi envelope.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaroubiExtensionArrowValues/article.tex --lean tests/GapKaroubiExtensionArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaroubiExtensionArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaroubiExtensionArrowValues "article.tex" "fnv1a64:e10a2e079c5390be" with GapKaroubiExtensionArrowValues.vocabulary
