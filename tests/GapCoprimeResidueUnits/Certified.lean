import GapCoprimeResidueUnits.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoprimeResidueUnits.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoprimeResidueUnits "article.tex" using GapCoprimeResidueUnits.Proofs
