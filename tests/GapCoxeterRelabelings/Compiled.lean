import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reindexing the simple reflections.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoxeterRelabelings/article.tex --lean tests/GapCoxeterRelabelings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoxeterRelabelings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoxeterRelabelings "article.tex" "fnv1a64:8a97ad6164d2ad0e" with GapCoxeterRelabelings.vocabulary
