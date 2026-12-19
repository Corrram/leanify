import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The counit equation for a comonad morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapComonadCounitMap/article.tex --lean tests/GapComonadCounitMap/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComonadCounitMap.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComonadCounitMap "article.tex" "fnv1a64:a4c0ff3123bae1e9" with GapComonadCounitMap.vocabulary
