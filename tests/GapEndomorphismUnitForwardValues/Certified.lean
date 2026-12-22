import GapEndomorphismUnitForwardValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapEndomorphismUnitForwardValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapEndomorphismUnitForwardValues "article.tex" using GapEndomorphismUnitForwardValues.Proofs
