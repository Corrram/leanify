import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): segment D, round 3: unital shelves and abelian racks, divisible and rootable groups, coset equivalence in additive groups, the free rank of an additive abelian group, linear and proper (semi)linear sets, double cosets, and the fixed points, blocks and quasi-preprimitive actions of additive groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapActions3/article.tex --lean tests/GapActions3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActions3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActions3 "article.tex" "fnv1a64:aa1969daeb65bdca" with GapActions3.vocabulary
