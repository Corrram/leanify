import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Group homology and projective resolutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentationHomologyModels/article.tex --lean tests/GapRepresentationHomologyModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentationHomologyModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentationHomologyModels "article.tex" "fnv1a64:138911a39cf6e4c1" with GapRepresentationHomologyModels.vocabulary
