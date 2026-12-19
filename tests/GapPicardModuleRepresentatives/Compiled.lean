import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Module representatives of Picard classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapPicardModuleRepresentatives/article.tex --lean tests/GapPicardModuleRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPicardModuleRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPicardModuleRepresentatives "article.tex" "fnv1a64:8e1abaa0bf500208" with GapPicardModuleRepresentatives.vocabulary
