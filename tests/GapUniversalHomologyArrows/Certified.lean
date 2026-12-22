import GapUniversalHomologyArrows.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUniversalHomologyArrows.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUniversalHomologyArrows "article.tex" using GapUniversalHomologyArrows.Proofs
