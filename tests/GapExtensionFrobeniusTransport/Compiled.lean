import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of the relative Frobenius.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtensionFrobeniusTransport/article.tex --lean tests/GapExtensionFrobeniusTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtensionFrobeniusTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtensionFrobeniusTransport "article.tex" "fnv1a64:c6313e4b14939c1a" with GapExtensionFrobeniusTransport.vocabulary
