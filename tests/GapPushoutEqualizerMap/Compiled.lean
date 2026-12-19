import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The canonical map into the equalizer of a pushout.
Regenerate the pin with

    lake exe leanify prepare tests/GapPushoutEqualizerMap/article.tex --lean tests/GapPushoutEqualizerMap/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPushoutEqualizerMap.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPushoutEqualizerMap "article.tex" "fnv1a64:5594e39a89576fec" with GapPushoutEqualizerMap.vocabulary
