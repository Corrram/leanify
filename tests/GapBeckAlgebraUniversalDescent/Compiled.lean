import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring a cofork of free algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapBeckAlgebraUniversalDescent/article.tex --lean tests/GapBeckAlgebraUniversalDescent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBeckAlgebraUniversalDescent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBeckAlgebraUniversalDescent "article.tex" "fnv1a64:4250367621aea8d0" with GapBeckAlgebraUniversalDescent.vocabulary
