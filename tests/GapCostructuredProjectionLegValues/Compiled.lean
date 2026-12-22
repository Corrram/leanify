import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The original leg of an iterated costructured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredProjectionLegValues/article.tex --lean tests/GapCostructuredProjectionLegValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredProjectionLegValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredProjectionLegValues "article.tex" "fnv1a64:59567c53e6da8067" with GapCostructuredProjectionLegValues.vocabulary
