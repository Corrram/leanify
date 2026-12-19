import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Automorphisms and units of endomorphism monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraAutomorphismMaps/article.tex --lean tests/GapAlgebraAutomorphismMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraAutomorphismMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraAutomorphismMaps "article.tex" "fnv1a64:12a4be2299f2ef59" with GapAlgebraAutomorphismMaps.vocabulary
