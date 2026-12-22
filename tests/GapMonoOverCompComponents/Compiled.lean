import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Carrier of the composition comparison on subobject representatives.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoOverCompComponents/article.tex --lean tests/GapMonoOverCompComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoOverCompComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoOverCompComponents "article.tex" "fnv1a64:b17ca1c245a14bf4" with GapMonoOverCompComponents.vocabulary
