import GapOverYonedaColimits.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOverYonedaColimits.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOverYonedaColimits "article.tex" using GapOverYonedaColimits.Proofs
