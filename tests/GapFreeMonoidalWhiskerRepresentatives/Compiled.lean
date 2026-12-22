import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A formal morphism and an object in a free monoidal category.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeMonoidalWhiskerRepresentatives/article.tex --lean tests/GapFreeMonoidalWhiskerRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeMonoidalWhiskerRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeMonoidalWhiskerRepresentatives "article.tex" "fnv1a64:8556df01eadee805" with GapFreeMonoidalWhiskerRepresentatives.vocabulary
