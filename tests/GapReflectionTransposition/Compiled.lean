import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transposition for reflective and coreflective functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapReflectionTransposition/article.tex --lean tests/GapReflectionTransposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReflectionTransposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReflectionTransposition "article.tex" "fnv1a64:b3a56c81d05665f0" with GapReflectionTransposition.vocabulary
