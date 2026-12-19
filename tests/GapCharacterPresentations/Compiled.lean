import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bundling character data.
Regenerate the pin with

    lake exe leanify prepare tests/GapCharacterPresentations/article.tex --lean tests/GapCharacterPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCharacterPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCharacterPresentations "article.tex" "fnv1a64:fe33215442203f41" with GapCharacterPresentations.vocabulary
