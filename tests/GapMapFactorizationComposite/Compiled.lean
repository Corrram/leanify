import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A factorization with prescribed classes of factors.
Regenerate the pin with

    lake exe leanify prepare tests/GapMapFactorizationComposite/article.tex --lean tests/GapMapFactorizationComposite/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMapFactorizationComposite.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMapFactorizationComposite "article.tex" "fnv1a64:01c35bf91f78654a" with GapMapFactorizationComposite.vocabulary
