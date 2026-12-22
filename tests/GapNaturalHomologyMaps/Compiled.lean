import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of homology projections and inclusions.
Regenerate the pin with

    lake exe leanify prepare tests/GapNaturalHomologyMaps/article.tex --lean tests/GapNaturalHomologyMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNaturalHomologyMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNaturalHomologyMaps "article.tex" "fnv1a64:ab589e486d961c75" with GapNaturalHomologyMaps.vocabulary
