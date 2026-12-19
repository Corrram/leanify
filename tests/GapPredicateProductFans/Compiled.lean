import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products partitioned by a predicate.
Regenerate the pin with

    lake exe leanify prepare tests/GapPredicateProductFans/article.tex --lean tests/GapPredicateProductFans/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPredicateProductFans.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPredicateProductFans "article.tex" "fnv1a64:5ca5bb082a87a9d6" with GapPredicateProductFans.vocabulary
