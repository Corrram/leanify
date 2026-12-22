import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Counit of the transported comonad.
Regenerate the pin with

    lake exe leanify prepare tests/GapComonadTransportCounitValues/article.tex --lean tests/GapComonadTransportCounitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComonadTransportCounitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComonadTransportCounitValues "article.tex" "fnv1a64:6aacd94e4cdffdff" with GapComonadTransportCounitValues.vocabulary
