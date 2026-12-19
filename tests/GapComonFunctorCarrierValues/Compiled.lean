import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The carrier of a pointwise comonoid object.
Regenerate the pin with

    lake exe leanify prepare tests/GapComonFunctorCarrierValues/article.tex --lean tests/GapComonFunctorCarrierValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComonFunctorCarrierValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComonFunctorCarrierValues "article.tex" "fnv1a64:567a12731239c26c" with GapComonFunctorCarrierValues.vocabulary
