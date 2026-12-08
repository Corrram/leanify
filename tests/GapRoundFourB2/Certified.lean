import GapRoundFourB2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRoundFourB2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRoundFourB2 "article.tex" using GapRoundFourB2.Proofs
