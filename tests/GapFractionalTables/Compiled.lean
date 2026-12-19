import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation and transposition of constraint tables.
Regenerate the pin with

    lake exe leanify prepare tests/GapFractionalTables/article.tex --lean tests/GapFractionalTables/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFractionalTables.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFractionalTables "article.tex" "fnv1a64:12c6edeb0220a44c" with GapFractionalTables.vocabulary
