import GapRoundFourA2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRoundFourA2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRoundFourA2 "article.tex" using GapRoundFourA2.Proofs
