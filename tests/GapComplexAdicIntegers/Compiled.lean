import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products of integral elements.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplexAdicIntegers/article.tex --lean tests/GapComplexAdicIntegers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplexAdicIntegers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplexAdicIntegers "article.tex" "fnv1a64:9ef9eee35c92313a" with GapComplexAdicIntegers.vocabulary
