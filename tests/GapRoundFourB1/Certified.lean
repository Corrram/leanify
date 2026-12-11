import GapRoundFourB1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRoundFourB1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRoundFourB1 "article.tex" using GapRoundFourB1.Proofs
