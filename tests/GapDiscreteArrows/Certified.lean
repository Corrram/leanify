import GapDiscreteArrows.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDiscreteArrows.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDiscreteArrows "article.tex" using GapDiscreteArrows.Proofs
