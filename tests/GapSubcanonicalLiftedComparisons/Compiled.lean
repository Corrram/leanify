import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The lifted Yoneda comparison for a subcanonical topology.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubcanonicalLiftedComparisons/article.tex --lean tests/GapSubcanonicalLiftedComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubcanonicalLiftedComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubcanonicalLiftedComparisons "article.tex" "fnv1a64:fd87d5e4bd29e85b" with GapSubcanonicalLiftedComparisons.vocabulary
