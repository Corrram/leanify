import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite reindexing of submersive presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentationReindexing/article.tex --lean tests/GapPresentationReindexing/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentationReindexing.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentationReindexing "article.tex" "fnv1a64:3719c7e6653f2007" with GapPresentationReindexing.vocabulary
