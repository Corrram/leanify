import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Membership in the sieve associated to a dense hypercover.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseHypercoverSieveMembership/article.tex --lean tests/GapDenseHypercoverSieveMembership/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseHypercoverSieveMembership.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseHypercoverSieveMembership "article.tex" "fnv1a64:57f804195bd94350" with GapDenseHypercoverSieveMembership.vocabulary
