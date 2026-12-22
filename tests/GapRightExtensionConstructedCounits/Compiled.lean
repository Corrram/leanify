import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The counit of a right extension from a given cell.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightExtensionConstructedCounits/article.tex --lean tests/GapRightExtensionConstructedCounits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightExtensionConstructedCounits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightExtensionConstructedCounits "article.tex" "fnv1a64:ca4b67ff5758fce9" with GapRightExtensionConstructedCounits.vocabulary
