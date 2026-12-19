import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bundling a lax monoidal functor preserves its action.
Regenerate the pin with

    lake exe leanify prepare tests/GapBundledLaxMonoidalValues/article.tex --lean tests/GapBundledLaxMonoidalValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBundledLaxMonoidalValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBundledLaxMonoidalValues "article.tex" "fnv1a64:4ca77de0a1353557" with GapBundledLaxMonoidalValues.vocabulary
