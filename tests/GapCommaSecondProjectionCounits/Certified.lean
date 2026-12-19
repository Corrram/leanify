import GapCommaSecondProjectionCounits.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCommaSecondProjectionCounits.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCommaSecondProjectionCounits "article.tex" using GapCommaSecondProjectionCounits.Proofs
