import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first arrow of a relation in a covering sieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverRelationSource/article.tex --lean tests/GapCoverRelationSource/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverRelationSource.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverRelationSource "article.tex" "fnv1a64:e1d470367c7eecfd" with GapCoverRelationSource.vocabulary
