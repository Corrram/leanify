import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The covariant colimit comparison at a chosen index.
Regenerate the pin with

    lake exe leanify prepare tests/GapCovariantColimitYonedaProjections/article.tex --lean tests/GapCovariantColimitYonedaProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCovariantColimitYonedaProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCovariantColimitYonedaProjections "article.tex" "fnv1a64:87e13db97fc18980" with GapCovariantColimitYonedaProjections.vocabulary
