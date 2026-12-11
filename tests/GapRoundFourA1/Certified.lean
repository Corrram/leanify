import GapRoundFourA1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRoundFourA1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRoundFourA1 "article.tex" using GapRoundFourA1.Proofs
