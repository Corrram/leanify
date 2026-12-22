import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The sieve of an overlap chart.
Regenerate the pin with

    lake exe leanify prepare tests/GapHypercoverOverlapSieves/article.tex --lean tests/GapHypercoverOverlapSieves/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHypercoverOverlapSieves.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHypercoverOverlapSieves "article.tex" "fnv1a64:dac6ed8b3e6611cf" with GapHypercoverOverlapSieves.vocabulary
