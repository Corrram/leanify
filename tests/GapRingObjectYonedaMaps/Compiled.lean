import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a representable ring presheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapRingObjectYonedaMaps/article.tex --lean tests/GapRingObjectYonedaMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRingObjectYonedaMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRingObjectYonedaMaps "article.tex" "fnv1a64:e971ad8898727310" with GapRingObjectYonedaMaps.vocabulary
