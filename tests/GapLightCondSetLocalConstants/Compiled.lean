import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Locally constant functions and light condensed objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapLightCondSetLocalConstants/article.tex --lean tests/GapLightCondSetLocalConstants/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLightCondSetLocalConstants.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLightCondSetLocalConstants "article.tex" "fnv1a64:37c8af865b5e1e97" with GapLightCondSetLocalConstants.vocabulary
