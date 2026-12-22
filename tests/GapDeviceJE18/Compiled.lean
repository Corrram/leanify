import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homological algebra and simplicial sets (agent JE, checkpoint 2): triangles of the derived category and snake diagrams of complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE18/article.tex --lean tests/GapDeviceJE18/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE18.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE18 "article.tex" "fnv1a64:945f421e71a538c7" with GapDeviceJE18.vocabulary
