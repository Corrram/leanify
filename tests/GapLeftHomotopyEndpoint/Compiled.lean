import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of a left homotopy at the first endpoint.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftHomotopyEndpoint/article.tex --lean tests/GapLeftHomotopyEndpoint/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftHomotopyEndpoint.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftHomotopyEndpoint "article.tex" "fnv1a64:8fab6c204a742e48" with GapLeftHomotopyEndpoint.vocabulary
