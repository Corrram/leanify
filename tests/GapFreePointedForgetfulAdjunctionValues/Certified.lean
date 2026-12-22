import GapFreePointedForgetfulAdjunctionValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFreePointedForgetfulAdjunctionValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFreePointedForgetfulAdjunctionValues "article.tex" using GapFreePointedForgetfulAdjunctionValues.Proofs
