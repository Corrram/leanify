import GapCategoricalRelations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCategoricalRelations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCategoricalRelations "article.tex" using GapCategoricalRelations.Proofs
