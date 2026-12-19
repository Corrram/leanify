import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left adjoint comparison from an invertible unit.
Regenerate the pin with

    lake exe leanify prepare tests/GapWhiskeredLCounitIsoOfIsIsoUnit/article.tex --lean tests/GapWhiskeredLCounitIsoOfIsIsoUnit/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWhiskeredLCounitIsoOfIsIsoUnit.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWhiskeredLCounitIsoOfIsIsoUnit "article.tex" "fnv1a64:b67eb121b28872f4" with GapWhiskeredLCounitIsoOfIsIsoUnit.vocabulary
