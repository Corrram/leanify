import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing states and input alphabets.
Regenerate the pin with

    lake exe leanify prepare tests/GapReindexedMachines/article.tex --lean tests/GapReindexedMachines/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReindexedMachines.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReindexedMachines "article.tex" "fnv1a64:49884e1b2a9aa547" with GapReindexedMachines.vocabulary
