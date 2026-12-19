import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extension and contraction of prime ideals.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrimeLocalizationSpectra/article.tex --lean tests/GapPrimeLocalizationSpectra/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrimeLocalizationSpectra.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrimeLocalizationSpectra "article.tex" "fnv1a64:294ba1ceaafae0d5" with GapPrimeLocalizationSpectra.vocabulary
