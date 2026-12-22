import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplicative maps of perfections.
Regenerate the pin with

    lake exe leanify prepare tests/GapPerfectionMonoidMaps/article.tex --lean tests/GapPerfectionMonoidMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPerfectionMonoidMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPerfectionMonoidMaps "article.tex" "fnv1a64:da48e037f7939e73" with GapPerfectionMonoidMaps.vocabulary
