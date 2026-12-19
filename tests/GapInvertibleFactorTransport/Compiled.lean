import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Invertibility under multiplication.
Regenerate the pin with

    lake exe leanify prepare tests/GapInvertibleFactorTransport/article.tex --lean tests/GapInvertibleFactorTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInvertibleFactorTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInvertibleFactorTransport "article.tex" "fnv1a64:0ca3473c6e719a2f" with GapInvertibleFactorTransport.vocabulary
