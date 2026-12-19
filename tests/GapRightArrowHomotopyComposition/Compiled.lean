import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composing arrow homotopies.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightArrowHomotopyComposition/article.tex --lean tests/GapRightArrowHomotopyComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightArrowHomotopyComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightArrowHomotopyComposition "article.tex" "fnv1a64:9c4d4d6a6190b644" with GapRightArrowHomotopyComposition.vocabulary
