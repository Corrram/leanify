import GapRoundFourB4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRoundFourB4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRoundFourB4 "article.tex" using GapRoundFourB4.Proofs
