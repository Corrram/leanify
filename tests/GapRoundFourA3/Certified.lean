import GapRoundFourA3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRoundFourA3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRoundFourA3 "article.tex" using GapRoundFourA3.Proofs
