import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homomorphisms on quotient groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuotientDescent/article.tex --lean tests/GapQuotientDescent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuotientDescent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuotientDescent "article.tex" "fnv1a64:5ed5f92690559319" with GapQuotientDescent.vocabulary
