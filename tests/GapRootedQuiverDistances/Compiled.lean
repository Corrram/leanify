import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Shortest paths from a root.
Regenerate the pin with

    lake exe leanify prepare tests/GapRootedQuiverDistances/article.tex --lean tests/GapRootedQuiverDistances/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRootedQuiverDistances.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRootedQuiverDistances "article.tex" "fnv1a64:b503ec71932b8d48" with GapRootedQuiverDistances.vocabulary
