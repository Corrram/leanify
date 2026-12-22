import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two sided ideals and regular bimodules.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularBimoduleSubmodules/article.tex --lean tests/GapRegularBimoduleSubmodules/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularBimoduleSubmodules.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularBimoduleSubmodules "article.tex" "fnv1a64:f509ce5eb0b4863a" with GapRegularBimoduleSubmodules.vocabulary
