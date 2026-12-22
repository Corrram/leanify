import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity on skyscraper sections.
Regenerate the pin with

    lake exe leanify prepare tests/GapSkyscraperSectionMaps/article.tex --lean tests/GapSkyscraperSectionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSkyscraperSectionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSkyscraperSectionMaps "article.tex" "fnv1a64:a1547699d65a386a" with GapSkyscraperSectionMaps.vocabulary
