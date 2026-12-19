import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The scheme theoretic image.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeImageMaps/article.tex --lean tests/GapSchemeImageMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeImageMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeImageMaps "article.tex" "fnv1a64:117c74ca71615996" with GapSchemeImageMaps.vocabulary
