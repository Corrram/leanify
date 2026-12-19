import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The equalizer in the lifted right adjoint construction.
Regenerate the pin with

    lake exe leanify prepare tests/GapLiftedAdjointEqualizerMaps/article.tex --lean tests/GapLiftedAdjointEqualizerMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLiftedAdjointEqualizerMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLiftedAdjointEqualizerMaps "article.tex" "fnv1a64:7ba1adec11a8e494" with GapLiftedAdjointEqualizerMaps.vocabulary
