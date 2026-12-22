import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projection of the monadic unit cofork.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonadicUnitCoforkLeg/article.tex --lean tests/GapMonadicUnitCoforkLeg/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonadicUnitCoforkLeg.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonadicUnitCoforkLeg "article.tex" "fnv1a64:9d1f05bb8ddafeaf" with GapMonadicUnitCoforkLeg.vocabulary
