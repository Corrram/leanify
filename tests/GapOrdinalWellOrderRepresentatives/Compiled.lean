import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ordinal representatives and well-foundedness.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrdinalWellOrderRepresentatives/article.tex --lean tests/GapOrdinalWellOrderRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrdinalWellOrderRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrdinalWellOrderRepresentatives "article.tex" "fnv1a64:eb1e33a992b85a8d" with GapOrdinalWellOrderRepresentatives.vocabulary
