import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Torsion at finite stages.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteStageTorsion/article.tex --lean tests/GapFiniteStageTorsion/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteStageTorsion.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteStageTorsion "article.tex" "fnv1a64:8acaa4190ee03fc7" with GapFiniteStageTorsion.vocabulary
