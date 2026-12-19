import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting a bicone along a zero-preserving functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapBiconeFunctorValues/article.tex --lean tests/GapBiconeFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBiconeFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBiconeFunctorValues "article.tex" "fnv1a64:d12c4953426fc5f1" with GapBiconeFunctorValues.vocabulary
