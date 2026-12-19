import GapFreeYonedaRelations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFreeYonedaRelations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFreeYonedaRelations "article.tex" using GapFreeYonedaRelations.Proofs
