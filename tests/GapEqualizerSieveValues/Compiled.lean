import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Membership in the equalizer sieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapEqualizerSieveValues/article.tex --lean tests/GapEqualizerSieveValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEqualizerSieveValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEqualizerSieveValues "article.tex" "fnv1a64:08936ef3a763740a" with GapEqualizerSieveValues.vocabulary
