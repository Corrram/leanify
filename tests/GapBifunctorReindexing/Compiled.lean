import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reversing the arguments of a natural transformation.
Regenerate the pin with

    lake exe leanify prepare tests/GapBifunctorReindexing/article.tex --lean tests/GapBifunctorReindexing/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBifunctorReindexing.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBifunctorReindexing "article.tex" "fnv1a64:5e290414bf3fd33d" with GapBifunctorReindexing.vocabulary
