import GapAdjacentFractionUpdates.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdjacentFractionUpdates.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdjacentFractionUpdates "article.tex" using GapAdjacentFractionUpdates.Proofs
