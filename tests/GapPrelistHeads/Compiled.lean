import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Atoms and lists.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrelistHeads/article.tex --lean tests/GapPrelistHeads/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrelistHeads.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrelistHeads "article.tex" "fnv1a64:12c3ae7e09359158" with GapPrelistHeads.vocabulary
