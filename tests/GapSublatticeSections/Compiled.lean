import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections of a family of sublattices.
Regenerate the pin with

    lake exe leanify prepare tests/GapSublatticeSections/article.tex --lean tests/GapSublatticeSections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSublatticeSections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSublatticeSections "article.tex" "fnv1a64:6863c4a83fa5acc1" with GapSublatticeSections.vocabulary
