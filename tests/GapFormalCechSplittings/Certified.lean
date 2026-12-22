import GapFormalCechSplittings.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFormalCechSplittings.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFormalCechSplittings "article.tex" using GapFormalCechSplittings.Proofs
