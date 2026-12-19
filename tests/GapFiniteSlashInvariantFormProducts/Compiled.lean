import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite products of slash invariant forms.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteSlashInvariantFormProducts/article.tex --lean tests/GapFiniteSlashInvariantFormProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteSlashInvariantFormProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteSlashInvariantFormProducts "article.tex" "fnv1a64:a855f00b6caff34a" with GapFiniteSlashInvariantFormProducts.vocabulary
