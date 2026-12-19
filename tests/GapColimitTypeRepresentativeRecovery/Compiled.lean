import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The canonical representative of a colimit element.
Regenerate the pin with

    lake exe leanify prepare tests/GapColimitTypeRepresentativeRecovery/article.tex --lean tests/GapColimitTypeRepresentativeRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapColimitTypeRepresentativeRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapColimitTypeRepresentativeRecovery "article.tex" "fnv1a64:d0e405e2191dc6c5" with GapColimitTypeRepresentativeRecovery.vocabulary
