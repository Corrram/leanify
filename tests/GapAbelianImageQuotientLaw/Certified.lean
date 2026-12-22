import GapAbelianImageQuotientLaw.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAbelianImageQuotientLaw.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAbelianImageQuotientLaw "article.tex" using GapAbelianImageQuotientLaw.Proofs
