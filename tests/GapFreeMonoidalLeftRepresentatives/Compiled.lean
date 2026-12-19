import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Formal objects for the left unitor in a free monoidal category.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeMonoidalLeftRepresentatives/article.tex --lean tests/GapFreeMonoidalLeftRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeMonoidalLeftRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeMonoidalLeftRepresentatives "article.tex" "fnv1a64:2d79b42a02009e72" with GapFreeMonoidalLeftRepresentatives.vocabulary
