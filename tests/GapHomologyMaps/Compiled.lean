import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness of induced maps on homology.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomologyMaps/article.tex --lean tests/GapHomologyMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomologyMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomologyMaps "article.tex" "fnv1a64:80582d4f1bf1c468" with GapHomologyMaps.vocabulary
