import GapInitialCochainHomology.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInitialCochainHomology.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInitialCochainHomology "article.tex" using GapInitialCochainHomology.Proofs
