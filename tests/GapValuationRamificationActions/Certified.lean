import GapValuationRamificationActions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapValuationRamificationActions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapValuationRamificationActions "article.tex" using GapValuationRamificationActions.Proofs
