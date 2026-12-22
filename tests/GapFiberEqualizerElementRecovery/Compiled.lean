import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a point in the equalizer fiber.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberEqualizerElementRecovery/article.tex --lean tests/GapFiberEqualizerElementRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberEqualizerElementRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberEqualizerElementRecovery "article.tex" "fnv1a64:d926b06577e13d50" with GapFiberEqualizerElementRecovery.vocabulary
