import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a comonad endomorphism from its oplax presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoricalComonadRecovery/article.tex --lean tests/GapBicategoricalComonadRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoricalComonadRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoricalComonadRecovery "article.tex" "fnv1a64:8908980ec00fa3ae" with GapBicategoricalComonadRecovery.vocabulary
