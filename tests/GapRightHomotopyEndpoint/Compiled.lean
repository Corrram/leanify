import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of a right homotopy at the first endpoint.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightHomotopyEndpoint/article.tex --lean tests/GapRightHomotopyEndpoint/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightHomotopyEndpoint.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightHomotopyEndpoint "article.tex" "fnv1a64:24f096f9fac70a38" with GapRightHomotopyEndpoint.vocabulary
