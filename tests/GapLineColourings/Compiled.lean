import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Monochromatic lines and alphabet maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapLineColourings/article.tex --lean tests/GapLineColourings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLineColourings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLineColourings "article.tex" "fnv1a64:75a446dfa11fa53d" with GapLineColourings.vocabulary
