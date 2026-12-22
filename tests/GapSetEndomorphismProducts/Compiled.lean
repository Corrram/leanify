import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplication of set endomorphisms agrees with composition.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetEndomorphismProducts/article.tex --lean tests/GapSetEndomorphismProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetEndomorphismProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetEndomorphismProducts "article.tex" "fnv1a64:927bd72ef0c8fad1" with GapSetEndomorphismProducts.vocabulary
