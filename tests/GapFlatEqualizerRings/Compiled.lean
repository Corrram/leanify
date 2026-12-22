import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equalizers of algebra maps under flat extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapFlatEqualizerRings/article.tex --lean tests/GapFlatEqualizerRings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFlatEqualizerRings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFlatEqualizerRings "article.tex" "fnv1a64:4bfaa4338dc49260" with GapFlatEqualizerRings.vocabulary
