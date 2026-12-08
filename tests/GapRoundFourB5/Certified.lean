import GapRoundFourB5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRoundFourB5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRoundFourB5 "article.tex" using GapRoundFourB5.Proofs
