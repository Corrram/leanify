import GapRoundFourB3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRoundFourB3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRoundFourB3 "article.tex" using GapRoundFourB3.Proofs
