import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The Frobenius image factorisation recovers the restricted composite.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularFrobeniusFactorisations/article.tex --lean tests/GapRegularFrobeniusFactorisations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularFrobeniusFactorisations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularFrobeniusFactorisations "article.tex" "fnv1a64:1d6cba15a4ae4f44" with GapRegularFrobeniusFactorisations.vocabulary
