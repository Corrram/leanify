import GapSndTwoPForgetfulAdjunctionValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSndTwoPForgetfulAdjunctionValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSndTwoPForgetfulAdjunctionValues "article.tex" using GapSndTwoPForgetfulAdjunctionValues.Proofs
