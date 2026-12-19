import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projective resolutions and Ext classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveExtRepresentatives/article.tex --lean tests/GapProjectiveExtRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveExtRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveExtRepresentatives "article.tex" "fnv1a64:b04da71463d6d5a5" with GapProjectiveExtRepresentatives.vocabulary
