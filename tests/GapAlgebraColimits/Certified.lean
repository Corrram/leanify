import GapAlgebraColimits.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAlgebraColimits.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAlgebraColimits "article.tex" using GapAlgebraColimits.Proofs
