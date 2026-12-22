import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending a diagram by its cocone.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoconeStageMaps/article.tex --lean tests/GapCoconeStageMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoconeStageMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoconeStageMaps "article.tex" "fnv1a64:867e659b60fbb7f4" with GapCoconeStageMaps.vocabulary
