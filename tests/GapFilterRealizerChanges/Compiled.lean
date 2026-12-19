import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the index of a filter basis.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilterRealizerChanges/article.tex --lean tests/GapFilterRealizerChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilterRealizerChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilterRealizerChanges "article.tex" "fnv1a64:97ffbafe5e0853c9" with GapFilterRealizerChanges.vocabulary
