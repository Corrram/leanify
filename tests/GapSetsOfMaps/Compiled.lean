import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sets of maps between two types as subjects: equicontinuous and point-separating sets of maps, the value set; a family of maps indexed by its own domain.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetsOfMaps/article.tex --lean tests/GapSetsOfMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetsOfMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetsOfMaps "article.tex" "fnv1a64:7209824048f1f442" with GapSetsOfMaps.vocabulary
