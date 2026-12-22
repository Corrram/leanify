import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The orthogonal complement of inner derivations.
Regenerate the pin with

    lake exe leanify prepare tests/GapLieAdjointOrthogonality/article.tex --lean tests/GapLieAdjointOrthogonality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLieAdjointOrthogonality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLieAdjointOrthogonality "article.tex" "fnv1a64:2ad2bca0ad08c0a9" with GapLieAdjointOrthogonality.vocabulary
