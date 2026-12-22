import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Intertwiners and underlying module maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntertwiningMaps/article.tex --lean tests/GapIntertwiningMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntertwiningMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntertwiningMaps "article.tex" "fnv1a64:931d98b1697484ba" with GapIntertwiningMaps.vocabulary
