import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bundling a uniformizer.
Regenerate the pin with

    lake exe leanify prepare tests/GapBundledUniformizerValues/article.tex --lean tests/GapBundledUniformizerValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBundledUniformizerValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBundledUniformizerValues "article.tex" "fnv1a64:ed51d192ef0622df" with GapBundledUniformizerValues.vocabulary
