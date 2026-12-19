import GapNonzeroValueRatios.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapNonzeroValueRatios.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapNonzeroValueRatios "article.tex" using GapNonzeroValueRatios.Proofs
