import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Single generator bases.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrincipalFilterBases/article.tex --lean tests/GapPrincipalFilterBases/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrincipalFilterBases.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrincipalFilterBases "article.tex" "fnv1a64:db38acdc1d439882" with GapPrincipalFilterBases.vocabulary
