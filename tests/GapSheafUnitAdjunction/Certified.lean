import GapSheafUnitAdjunction.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSheafUnitAdjunction.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSheafUnitAdjunction "article.tex" using GapSheafUnitAdjunction.Proofs
