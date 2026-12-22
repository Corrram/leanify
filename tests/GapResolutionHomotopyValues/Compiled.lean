import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating the resolution functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapResolutionHomotopyValues/article.tex --lean tests/GapResolutionHomotopyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapResolutionHomotopyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapResolutionHomotopyValues "article.tex" "fnv1a64:1c4223096ed9c67a" with GapResolutionHomotopyValues.vocabulary
