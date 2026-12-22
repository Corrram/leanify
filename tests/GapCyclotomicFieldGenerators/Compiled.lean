import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Power bases of cyclotomic extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapCyclotomicFieldGenerators/article.tex --lean tests/GapCyclotomicFieldGenerators/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCyclotomicFieldGenerators.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCyclotomicFieldGenerators "article.tex" "fnv1a64:56c26e4b208079a5" with GapCyclotomicFieldGenerators.vocabulary
