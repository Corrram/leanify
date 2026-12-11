import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger skipped before and reopened by the audit of 2026-12-08: actions by automorphisms, left- and right-ordered groups, truncated subtraction, torsors, additive actions, boolean and power-associative rings, resultants, primitive roots of unity, normed groups, the Akra-Bazzi growth condition, products of commuting elements, prime factors, Klein four-groups, function fields, Heyting-regular elements, semisimple Lie algebras, primary modules, finitely presented additive groups, multiples and integer powers, the parts of an element of an l-group; the cyclic shift of the field permutations.
Regenerate the pin with

    lake exe leanify prepare tests/GapReopenedA4/article.tex --lean tests/GapReopenedA4/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReopenedA4.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["permutations"]

#leanify_article GapReopenedA4 "article.tex" "fnv1a64:748ca5e3bd3b341d" with GapReopenedA4.vocabulary
