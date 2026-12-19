import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The coequalizer of a regular epimorphic counit.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularCounitCoequalizerValues/article.tex --lean tests/GapRegularCounitCoequalizerValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularCounitCoequalizerValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularCounitCoequalizerValues "article.tex" "fnv1a64:3422e12f000969a7" with GapRegularCounitCoequalizerValues.vocabulary
