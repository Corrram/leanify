import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Removing an identity from a left extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionUnitRemoval/article.tex --lean tests/GapLeftExtensionUnitRemoval/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionUnitRemoval.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionUnitRemoval "article.tex" "fnv1a64:2d4b8732fb679da4" with GapLeftExtensionUnitRemoval.vocabulary
