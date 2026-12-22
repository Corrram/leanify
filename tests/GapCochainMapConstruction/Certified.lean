import GapCochainMapConstruction.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCochainMapConstruction.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCochainMapConstruction "article.tex" using GapCochainMapConstruction.Proofs
