import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections of open subschemes and maps of closed subschemes.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubschemeCorrespondences/article.tex --lean tests/GapSubschemeCorrespondences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubschemeCorrespondences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubschemeCorrespondences "article.tex" "fnv1a64:c3d2ee3c9035452b" with GapSubschemeCorrespondences.vocabulary
