import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relabeling words in a free monoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddFreeWordRelabeling/article.tex --lean tests/GapAddFreeWordRelabeling/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddFreeWordRelabeling.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddFreeWordRelabeling "article.tex" "fnv1a64:0e3f05e63499b238" with GapAddFreeWordRelabeling.vocabulary
