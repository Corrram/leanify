import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The differential of a homotopy.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomotopyComponents/article.tex --lean tests/GapHomotopyComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomotopyComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomotopyComponents "article.tex" "fnv1a64:8a27215d74956577" with GapHomotopyComponents.vocabulary
