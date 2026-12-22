import GapRightExtendedHomologyLimits.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRightExtendedHomologyLimits.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRightExtendedHomologyLimits "article.tex" using GapRightExtendedHomologyLimits.Proofs
