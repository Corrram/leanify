import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The half braiding square for a morphism in the monoidal center.
Regenerate the pin with

    lake exe leanify prepare tests/GapCentralMapNaturality/article.tex --lean tests/GapCentralMapNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCentralMapNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCentralMapNaturality "article.tex" "fnv1a64:980f68a9c7e94b02" with GapCentralMapNaturality.vocabulary
