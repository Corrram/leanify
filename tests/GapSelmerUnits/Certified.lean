import GapSelmerUnits.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSelmerUnits.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSelmerUnits "article.tex" using GapSelmerUnits.Proofs
