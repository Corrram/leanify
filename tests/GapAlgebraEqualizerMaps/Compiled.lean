import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equalizers of algebra maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraEqualizerMaps/article.tex --lean tests/GapAlgebraEqualizerMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraEqualizerMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraEqualizerMaps "article.tex" "fnv1a64:b763b1ee24d2d001" with GapAlgebraEqualizerMaps.vocabulary
