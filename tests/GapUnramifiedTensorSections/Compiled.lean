import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A section over an unramified algebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnramifiedTensorSections/article.tex --lean tests/GapUnramifiedTensorSections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnramifiedTensorSections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnramifiedTensorSections "article.tex" "fnv1a64:868e4d5f45478ae4" with GapUnramifiedTensorSections.vocabulary
