import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an endomorphism from its family of fiber values.
Regenerate the pin with

    lake exe leanify prepare tests/GapGaloisFiberSectionRecovery/article.tex --lean tests/GapGaloisFiberSectionRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGaloisFiberSectionRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGaloisFiberSectionRecovery "article.tex" "fnv1a64:e756a542ca2e502d" with GapGaloisFiberSectionRecovery.vocabulary
