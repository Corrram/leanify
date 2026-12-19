import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit of a left extension from a given cell.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionConstructedUnits/article.tex --lean tests/GapLeftExtensionConstructedUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionConstructedUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionConstructedUnits "article.tex" "fnv1a64:71ccfd20ab1cc570" with GapLeftExtensionConstructedUnits.vocabulary
