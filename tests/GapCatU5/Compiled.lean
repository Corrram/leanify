import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger about classes of morphisms of a category (`Let $W$ be a class of morphisms of $C$.`, `$f\in W$`, multiplicative, stable under composition or base change, the classes of monomorphisms, epimorphisms and isomorphisms, lifting classes, inverted by and localizing at), classes of objects (isomorphism-closed subsets, isomorphism closures, the essential image of a functor, separating classes), limits and colimits of a functor said by their points (`$L$ is a limit of $F$`) and forks said by their morphisms (equalizers, coequalizers, kernels, cokernels).
Regenerate the pin with

    lake exe leanify prepare tests/GapCatU5/article.tex --lean tests/GapCatU5/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatU5.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatU5 "article.tex" "fnv1a64:77875ee4c752cf92" with GapCatU5.vocabulary
