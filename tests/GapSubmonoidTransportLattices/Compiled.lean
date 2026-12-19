import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of submonoid joins and meets.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubmonoidTransportLattices/article.tex --lean tests/GapSubmonoidTransportLattices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubmonoidTransportLattices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubmonoidTransportLattices "article.tex" "fnv1a64:913ec5307d18c2ce" with GapSubmonoidTransportLattices.vocabulary
