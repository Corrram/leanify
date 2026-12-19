import GapFormalGroupAxes.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFormalGroupAxes.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFormalGroupAxes "article.tex" using GapFormalGroupAxes.Proofs
