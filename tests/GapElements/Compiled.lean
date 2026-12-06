import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`), segment B, round 2: elements of monoids, maps and lattice-ordered groups: conjugates, self-inverse and irreducible elements, odd, even and antiperiodic maps, supports, absolute values, positive and negative parts, floors and the Kleene star.
Regenerate the pin with

    lake exe leanify prepare tests/GapElements/article.tex --lean tests/GapElements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapElements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapElements "article.tex" "fnv1a64:29cc70d0c8565315" with GapElements.vocabulary
