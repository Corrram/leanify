import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Formal arrows for the associator in a free bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeBicategoryAssociatorRepresentatives/article.tex --lean tests/GapFreeBicategoryAssociatorRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeBicategoryAssociatorRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeBicategoryAssociatorRepresentatives "article.tex" "fnv1a64:1025a0a89923efe4" with GapFreeBicategoryAssociatorRepresentatives.vocabulary
