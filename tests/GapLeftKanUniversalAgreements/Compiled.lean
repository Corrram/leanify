import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Agreement of the pointwise and ordinary universal structures for left Kan extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftKanUniversalAgreements/article.tex --lean tests/GapLeftKanUniversalAgreements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftKanUniversalAgreements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftKanUniversalAgreements "article.tex" "fnv1a64:8f0ff6ed38292d09" with GapLeftKanUniversalAgreements.vocabulary
