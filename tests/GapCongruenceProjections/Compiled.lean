import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Congruences and substructures.
Regenerate the pin with

    lake exe leanify prepare tests/GapCongruenceProjections/article.tex --lean tests/GapCongruenceProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCongruenceProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCongruenceProjections "article.tex" "fnv1a64:52098c17a9e57573" with GapCongruenceProjections.vocabulary
