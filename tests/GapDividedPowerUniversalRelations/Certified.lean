import GapDividedPowerUniversalRelations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDividedPowerUniversalRelations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDividedPowerUniversalRelations "article.tex" using GapDividedPowerUniversalRelations.Proofs
