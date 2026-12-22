import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equalizers after extension of scalars.
Regenerate the pin with

    lake exe leanify prepare tests/GapBaseChangeEqualizerCones/article.tex --lean tests/GapBaseChangeEqualizerCones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBaseChangeEqualizerCones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBaseChangeEqualizerCones "article.tex" "fnv1a64:94cc93edf1c59c66" with GapBaseChangeEqualizerCones.vocabulary
