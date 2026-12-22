import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps out of representable colimits.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaColimitMaps/article.tex --lean tests/GapYonedaColimitMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaColimitMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaColimitMaps "article.tex" "fnv1a64:da79d580073dac10" with GapYonedaColimitMaps.vocabulary
