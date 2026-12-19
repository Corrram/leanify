import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recursion on well founded orders.
Regenerate the pin with

    lake exe leanify prepare tests/GapWellFoundedOrderRecursion/article.tex --lean tests/GapWellFoundedOrderRecursion/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWellFoundedOrderRecursion.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWellFoundedOrderRecursion "article.tex" "fnv1a64:d79b91ecf4dac932" with GapWellFoundedOrderRecursion.vocabulary
